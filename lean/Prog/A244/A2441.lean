import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C003
import Seq.B000.C004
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
import Seq.B000.C017
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C025
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C033
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C038
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C048
import Seq.B000.C050
import Seq.B000.C053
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
import Seq.B001.C010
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
import Seq.B003.C003
import Seq.B003.C004
import Seq.B003.C005
import Seq.B003.C006
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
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
# A244100: Number of ballot sequences of length n having 3 largest parts.

The programs for A244100, there is no canonical definition to state claims against.
-/

/-! ## A244100.P12941495809909005468

`A238123(A167614(n+2))`
-/

namespace A244100.P12941495809909005468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238123 (A167614 (n + 2)).toNat

end

end A244100.P12941495809909005468

/-!
# A244101: Number of ballot sequences of length n having 4 largest parts.

The programs for A244101, there is no canonical definition to state claims against.
-/

/-! ## A244101.P5664273398406507297

`A238123(∑[n+4]+10)`
-/

namespace A244101.P5664273398406507297
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238123 (∑ j ∈ Finset.range (n + 1), f1 j + 10)

end

end A244101.P5664273398406507297

/-!
# A244102: Number of ballot sequences of length n having 5 largest parts.

The programs for A244102, there is no canonical definition to state claims against.
-/

/-! ## A244102.P16554185572471895443

`A238123(A167499(n+4))`
-/

namespace A244102.P16554185572471895443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238123 (A167499 (n + 4)).toNat

end

end A244102.P16554185572471895443

/-! ## A244102.P8406027342749259403

`A141058(A101582(n+1))`
-/

namespace A244102.P8406027342749259403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141058 (A101582 (n + 1)).toNat

end

end A244102.P8406027342749259403

/-! ## A244102.P2232731827027242301

`A108429(A262034(n+1))`
-/

namespace A244102.P2232731827027242301
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108429 (A262034 (n + 1)).toNat

end

end A244102.P2232731827027242301

/-!
# A244103: Number of ballot sequences of length n having 6 largest parts.

The programs for A244103, there is no canonical definition to state claims against.
-/

/-! ## A244103.P10506177586155127209

`A238123(A167499(n+5)+1)`
-/

namespace A244103.P10506177586155127209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238123 (A167499 (n + 5) + 1).toNat

end

end A244103.P10506177586155127209

/-! ## A244103.P15786539124512288294

`A140344(A398053(n+1))`
-/

namespace A244103.P15786539124512288294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140344 (A398053 (n + 1)).toNat

end

end A244103.P15786539124512288294

/-! ## A244103.P5452281769228414391

`A108429(A178132(n))`
-/

namespace A244103.P5452281769228414391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108429 (A178132 n).toNat

end

end A244103.P5452281769228414391

/-! ## A244103.P5406152267378057977

`A127767(A050587(n+1))`
-/

namespace A244103.P5406152267378057977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127767 (A050587 (n + 1)).toNat

end

end A244103.P5406152267378057977

/-!
# A244104: Number of ballot sequences of length n having 7 largest parts.

The programs for A244104, there is no canonical definition to state claims against.
-/

/-! ## A244104.P14638091157481284122

`A238123(A167499(n+6)+2)`
-/

namespace A244104.P14638091157481284122
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238123 (A167499 (n + 6) + 2).toNat

end

end A244104.P14638091157481284122

/-! ## A244104.P4702058792083309382

`A140344(A274830(n+2))`
-/

namespace A244104.P4702058792083309382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140344 (A274830 (n + 2)).toNat

end

end A244104.P4702058792083309382

/-! ## A244104.P3636280505886121325

`A034441((a(n-1)+n)²)` with `a(0)=1`
-/

namespace A244104.P3636280505886121325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A034441 ((a (n - 1) + (n : ℤ)) ^ 2).toNat

end

end A244104.P3636280505886121325

/-! ## A244104.P12547594117007555136

`A216273(A042423(n))`
-/

namespace A244104.P12547594117007555136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216273 (A042423 n).toNat

end

end A244104.P12547594117007555136

/-!
# A244105: Number of ballot sequences of length n having 8 largest parts.

The programs for A244105, there is no canonical definition to state claims against.
-/

/-! ## A244105.P401816952488307277

`A238123(A034856(n+7)+10)`
-/

namespace A244105.P401816952488307277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238123 (A034856 (n + 7) + 10).toNat

end

end A244105.P401816952488307277

/-! ## A244105.P14150099450640883923

`A081290(A109487(n))`
-/

namespace A244105.P14150099450640883923
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081290 (A109487 n).toNat

end

end A244105.P14150099450640883923

/-! ## A244105.P17439327493032074885

`A062103(A042237(n+1))`
-/

namespace A244105.P17439327493032074885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062103 (A042237 (n + 1)).toNat

end

end A244105.P17439327493032074885

/-! ## A244105.P10912775925266285266

`A275326(A096166(n+1))`
-/

namespace A244105.P10912775925266285266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275326 (A096166 (n + 1)).toNat

end

end A244105.P10912775925266285266

/-! ## A244105.P17795062754600656436

`A257813(A376787(n+1))`
-/

namespace A244105.P17795062754600656436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257813 (A376787 (n + 1)).toNat

end

end A244105.P17795062754600656436

/-!
# A244106: Number of ballot sequences of length n having 9 largest parts.

The programs for A244106, there is no canonical definition to state claims against.
-/

/-! ## A244106.P6180363184426755786

`A238123(A046691(n+7)+13)`
-/

namespace A244106.P6180363184426755786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238123 (A046691 (n + 7) + 13).toNat

end

end A244106.P6180363184426755786

/-! ## A244106.P2834986221682371838

`A091684(A188897(n+1))`
-/

namespace A244106.P2834986221682371838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091684 (A188897 (n + 1)).toNat

end

end A244106.P2834986221682371838

/-! ## A244106.P9675775522826974144

`A384685(A122056(n+1))`
-/

namespace A244106.P9675775522826974144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384685 (A122056 (n + 1)).toNat

end

end A244106.P9675775522826974144

/-! ## A244106.P11680193690124084885

`A062103(A091861(n+2))`
-/

namespace A244106.P11680193690124084885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062103 (A091861 (n + 2)).toNat

end

end A244106.P11680193690124084885

/-! ## A244106.P15182701947061466350

`A059707(A244105(n+8))`
-/

namespace A244106.P15182701947061466350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059707 (A244105 (n + 8)).toNat

end

end A244106.P15182701947061466350

/-!
# A244107: Number of ballot sequences of length n having 10 largest parts.

The programs for A244107, there is no canonical definition to state claims against.
-/

/-! ## A244107.P1021443613336313929

`A238123(eq[10, A002262(n)])`
-/

namespace A244107.P1021443613336313929
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238123 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A244107.P1021443613336313929

/-! ## A244107.P14285562795276637606

`A395304(A049623(n))`
-/

namespace A244107.P14285562795276637606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A395304 (A049623 n).toNat

end

end A244107.P14285562795276637606

/-! ## A244107.P5925009570037451618

`A122890(A025707(n+1))`
-/

namespace A244107.P5925009570037451618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122890 (A025707 (n + 1)).toNat

end

end A244107.P5925009570037451618

/-! ## A244107.P13644851287442869142

`A318808(A293059(n+1))`
-/

namespace A244107.P13644851287442869142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318808 (A293059 (n + 1)).toNat

end

end A244107.P13644851287442869142

/-!
# A244111: Primes p such that p + phi(p) + mu(phi(p)) is also prime.

The programs for A244111, there is no canonical definition to state claims against.
-/

/-! ## A244111.P10668278472602718177

`ceil(A153208(n+1)/2)`
-/

namespace A244111.P10668278472602718177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A153208 (n + 1) : ℚ) / 2⌉

end

end A244111.P10668278472602718177

/-! ## A244111.P16772815305875317639

`∩[A005382(n+1), A049092(n+1)]`
-/

namespace A244111.P16772815305875317639
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005382 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049092 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A244111.P16772815305875317639

/-! ## A244111.P5129585396231409372

`∩[A049092(n+1), A174568(n+1)]`
-/

namespace A244111.P5129585396231409372
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049092 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174568 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A244111.P5129585396231409372

/-! ## A244111.P11085649380272172671

`∩[A049092(n+1), A265394(n+1)]`
-/

namespace A244111.P11085649380272172671
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049092 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265394 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A244111.P11085649380272172671

/-! ## A244111.P17816678015252748101

`∩[A049092(n+1), A384020(n+1)]`
-/

namespace A244111.P17816678015252748101
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049092 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384020 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A244111.P17816678015252748101

/-! ## A244111.P17755009783559617039

`∩[A049092(n+1), A068080(n+1)]`
-/

namespace A244111.P17755009783559617039
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049092 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068080 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A244111.P17755009783559617039

/-! ## A244111.P17260795961048365476

`∩[A049092(n+1), A119681(n+1)]`
-/

namespace A244111.P17260795961048365476
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049092 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119681 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A244111.P17260795961048365476

/-! ## A244111.P9562556869465766264

`∩[A049092(n+1), A177965(n+1)]`
-/

namespace A244111.P9562556869465766264
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049092 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177965 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A244111.P9562556869465766264

/-! ## A244111.P14152006168921239075

`∩[A049092(n+1), A390099(n+1)]`
-/

namespace A244111.P14152006168921239075
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049092 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390099 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A244111.P14152006168921239075

/-! ## A244111.P8994074300847454895

`∩[A005382(n+1), A399725(n+1)]`
-/

namespace A244111.P8994074300847454895
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005382 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399725 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A244111.P8994074300847454895

/-! ## A244111.P6081162463301562113

`∩[A049092(n+1), A104280(n+1)]`
-/

namespace A244111.P6081162463301562113
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049092 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104280 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A244111.P6081162463301562113

/-! ## A244111.P16089036666959868934

`∩[A006254(n+1), A049092(n+1)]`
-/

namespace A244111.P16089036666959868934
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006254 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049092 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A244111.P16089036666959868934

/-! ## A244111.P3471957085946339289

`∩[A049092(n+1), A111333(n+1)]`
-/

namespace A244111.P3471957085946339289
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049092 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111333 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A244111.P3471957085946339289

/-! ## A244111.P4521183825391861927

`A000265(A153208(n+1)+1)`
-/

namespace A244111.P4521183825391861927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (A153208 (n + 1) + 1).toNat

end

end A244111.P4521183825391861927

/-! ## A244111.P1708021047686248836

`A006530(A153208(n+1)+1)`
-/

namespace A244111.P1708021047686248836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A153208 (n + 1) + 1).toNat

end

end A244111.P1708021047686248836

/-! ## A244111.P12902156879888153728

`A000010(A153208(n+1)+1)+1`
-/

namespace A244111.P12902156879888153728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (A153208 (n + 1) + 1).toNat + 1

end

end A244111.P12902156879888153728

/-! ## A244111.P944061169155808177

`∩[A005382(n+1), A072284(n+1)]`
-/

namespace A244111.P944061169155808177
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005382 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072284 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A244111.P944061169155808177

/-! ## A244111.P2754973309059050933

`A034699(A153208(n+1)+1)`
-/

namespace A244111.P2754973309059050933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034699 (A153208 (n + 1) + 1).toNat

end

end A244111.P2754973309059050933

/-! ## A244111.P18424047617932450387

`A373368(A153208(n+1)+1)`
-/

namespace A244111.P18424047617932450387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373368 (A153208 (n + 1) + 1).toNat

end

end A244111.P18424047617932450387

/-! ## A244111.P11228410888754754595

`∩[A005382(n+1), A049197(n+1)]`
-/

namespace A244111.P11228410888754754595
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005382 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049197 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A244111.P11228410888754754595

/-!
# A244112: Reverse digit count of n in decimal representation.

The programs for A244112, there is no canonical definition to state claims against.
-/

/-! ## A244112.P1180072233240028641

`A045918(A004186(n))`
-/

namespace A244112.P1180072233240028641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045918 (A004186 n).toNat

end

end A244112.P1180072233240028641

/-! ## A244112.P8765558483508100623

`A097601(A004186(n))+A047842(n)`
-/

namespace A244112.P8765558483508100623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097601 (A004186 n).toNat + A047842 n

end

end A244112.P8765558483508100623

/-! ## A244112.P18090589117377481280

`A097601(n)+A097598(n)`
-/

namespace A244112.P18090589117377481280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097601 n + A097598 n

end

end A244112.P18090589117377481280

/-! ## A244112.P9161532644479406840

`max(A045918(n), A097598(n))`
-/

namespace A244112.P9161532644479406840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  max (A045918 n) (A097598 n)

end

end A244112.P9161532644479406840

/-! ## A244112.P5550023818285517368

`A097598(n)+A045918(n)-A047842(n)`
-/

namespace A244112.P5550023818285517368
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097598 n + A045918 n - A047842 n

end

end A244112.P5550023818285517368

/-!
# A244114: Prime lucky numbers that are palindromic in base 2.

The programs for A244114, there is no canonical definition to state claims against.
-/

/-! ## A244114.P7642590411881618022

`∩[A006995(n+1), A031157(n+1)]`
-/

namespace A244114.P7642590411881618022
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006995 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031157 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A244114.P7642590411881618022

/-! ## A244114.P14727510232945370586

`∩[A016041(n+1), A031157(n+1)]`
-/

namespace A244114.P14727510232945370586
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016041 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031157 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A244114.P14727510232945370586

/-! ## A244114.P14270629436199942344

`∩[A031157(n+1), A044918(n+1)]`
-/

namespace A244114.P14270629436199942344
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031157 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A044918 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A244114.P14270629436199942344

/-! ## A244114.P15566015592225044691

`∩[A031157(n+1), A163410(n+1)]`
-/

namespace A244114.P15566015592225044691
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031157 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163410 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A244114.P15566015592225044691

/-! ## A244114.P5746104409960869457

`∩[A031157(n+1), A180204(n+1)]`
-/

namespace A244114.P5746104409960869457
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031157 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180204 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A244114.P5746104409960869457

/-!
# A244116: Triangle read by rows: coefficients T(n,k) of a binomial decomposition of 1 as Sum_{k=0..n} T(n,k)*binomial(n,k).

The programs for A244116, there is no canonical definition to state claims against.
-/

/-! ## A244116.P6227776955062542947

`A244117(n)/A007318(n)`
-/

namespace A244116.P6227776955062542947
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244117 n : ℚ) / (A007318 n : ℚ)

end

end A244116.P6227776955062542947

/-! ## A244116.P12258590044974382433

`A244117(n)/A091918(n)`
-/

namespace A244116.P12258590044974382433
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244117 n : ℚ) / (A091918 n : ℚ)

end

end A244116.P12258590044974382433

/-! ## A244116.P1204628240227837823

`A244117(n)/A132749(n)`
-/

namespace A244116.P1204628240227837823
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244117 n : ℚ) / (A132749 n : ℚ)

end

end A244116.P1204628240227837823

/-! ## A244116.P9421176285819004234

`A244117(n)/A135227(n)`
-/

namespace A244116.P9421176285819004234
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244117 n : ℚ) / (A135227 n : ℚ)

end

end A244116.P9421176285819004234

/-! ## A244116.P1837933662455752896

`A244117(n)/A183154(n)`
-/

namespace A244116.P1837933662455752896
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244117 n : ℚ) / (A183154 n : ℚ)

end

end A244116.P1837933662455752896

/-! ## A244116.P16017044189700175212

`A244117(n)/abs(A130595(n))`
-/

namespace A244116.P16017044189700175212
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244117 n : ℚ) / (|A130595 n| : ℚ)

end

end A244116.P16017044189700175212

/-! ## A244116.P7257663634803889955

`A244117(n)/sqrt(A008459(n))`
-/

namespace A244116.P7257663634803889955
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A244117 n : ℝ) / Real.sqrt (A008459 n : ℝ)

end

end A244116.P7257663634803889955

/-!
# A244117: Triangle read by rows: terms of a binomial decomposition of 1 as Sum(k=0..n)T(n,k).

The programs for A244117, there is no canonical definition to state claims against.
-/

/-! ## A244117.P5186815278995221669

`A007318(n)*A244116(n)`
-/

namespace A244117.P5186815278995221669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A244116 n

end

end A244117.P5186815278995221669

/-! ## A244117.P803470554824029368

`A091918(n)*A244116(n)`
-/

namespace A244117.P803470554824029368
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091918 n * A244116 n

end

end A244117.P803470554824029368

/-! ## A244117.P2103265878676693939

`A132749(n)*A244116(n)`
-/

namespace A244117.P2103265878676693939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132749 n * A244116 n

end

end A244117.P2103265878676693939

/-! ## A244117.P10147634499269378584

`A135227(n)*A244116(n)`
-/

namespace A244117.P10147634499269378584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135227 n * A244116 n

end

end A244117.P10147634499269378584

/-! ## A244117.P2487389218320391852

`A183154(n)*A244116(n)`
-/

namespace A244117.P2487389218320391852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183154 n * A244116 n

end

end A244117.P2487389218320391852

/-! ## A244117.P611652394448544621

`A206735(n)*A244116(n)`
-/

namespace A244117.P611652394448544621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206735 n * A244116 n

end

end A244117.P611652394448544621

/-! ## A244117.P11289929842735249440

`abs(A130595(n))*A244116(n)`
-/

namespace A244117.P11289929842735249440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A130595 n| * A244116 n

end

end A244117.P11289929842735249440

/-! ## A244117.P4651930375956731841

`sqrt(A008459(n))*A244116(n)`
-/

namespace A244117.P4651930375956731841
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A008459 n : ℝ) * (A244116 n : ℝ)

end

end A244117.P4651930375956731841

/-! ## A244117.P17059121142536797053

`Δ[A102363(n)]*A244116(n)`
-/

namespace A244117.P17059121142536797053
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102363 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A244116 n

end

end A244117.P17059121142536797053

/-! ## A244117.P15280230294040608818

`A028326(n)/2*A244116(n)`
-/

namespace A244117.P15280230294040608818
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028326 n : ℚ) / 2 * (A244116 n : ℚ)

end

end A244117.P15280230294040608818

/-! ## A244117.P17674941058951026610

`A074909(A083920(n))*A244116(n)`
-/

namespace A244117.P17674941058951026610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074909 (A083920 n).toNat * A244116 n

end

end A244117.P17674941058951026610

/-! ## A244117.P5613752407968464342

`A014682(A028326(n))*A244116(n)`
-/

namespace A244117.P5613752407968464342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A028326 n).toNat * A244116 n

end

end A244117.P5613752407968464342

/-! ## A244117.P3716593986372154151

`A008619(A109128(n))*A244116(n)`
-/

namespace A244117.P3716593986372154151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A109128 n).toNat * A244116 n

end

end A244117.P3716593986372154151

/-!
# A244118: Triangle read by rows: coefficients T(n,k) of a binomial decomposition of 1 as Sum_{k=0..n} T(n,k)*binomial(n,k).

The programs for A244118, the canonical program `A244118.P17660869933743092581` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A244118 has offset 0).

The definition of A244118 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1580 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A244118.P2646970911579149348

`A244132(∑[A035214(n)])/A002260(n+1)`
-/

namespace A244118.P2646970911579149348
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035214 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244132 (∑ j ∈ Finset.range (n + 1), f1 j).toNat : ℚ) / (A002260 (n + 1) : ℚ)

end

end A244118.P2646970911579149348

namespace A244118

/-- `A244132(∑[A035214(n)])/A002260(n+1)` -/
def P2646970911579149348.Spec : Prop :=
  ∀ n, P2646970911579149348.a n = (A244118 n : ℚ)

end A244118

/-! ## A244118.P17660869933743092581

`A244119(n)/A007318(n)`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A244118

/-- `A244119(n)/A007318(n)` -/
def P17660869933743092581.Spec : Prop :=
  ∀ n, P17660869933743092581.a n = (A244118 n : ℚ)

end A244118

/-! ## A244118.P4236874401083510974

`A244119(n)/A091918(n)`
-/

namespace A244118.P4236874401083510974
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244119 n : ℚ) / (A091918 n : ℚ)

end

end A244118.P4236874401083510974

namespace A244118

/-- `A244119(n)/A091918(n)` -/
def P4236874401083510974.Spec : Prop :=
  ∀ n, P4236874401083510974.a n = (A244118 n : ℚ)

end A244118

/-! ## A244118.P1230401876722367624

`A244119(n)/A132749(n)`
-/

namespace A244118.P1230401876722367624
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244119 n : ℚ) / (A132749 n : ℚ)

end

end A244118.P1230401876722367624

namespace A244118

/-- `A244119(n)/A132749(n)` -/
def P1230401876722367624.Spec : Prop :=
  ∀ n, P1230401876722367624.a n = (A244118 n : ℚ)

end A244118

/-! ## A244118.P8620906158717158891

`A244119(n)/A135227(n)`
-/

namespace A244118.P8620906158717158891
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244119 n : ℚ) / (A135227 n : ℚ)

end

end A244118.P8620906158717158891

namespace A244118

/-- `A244119(n)/A135227(n)` -/
def P8620906158717158891.Spec : Prop :=
  ∀ n, P8620906158717158891.a n = (A244118 n : ℚ)

end A244118

/-! ## A244118.P12126193271574002098

`A244119(n)/A183154(n)`
-/

namespace A244118.P12126193271574002098
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244119 n : ℚ) / (A183154 n : ℚ)

end

end A244118.P12126193271574002098

namespace A244118

/-- `A244119(n)/A183154(n)` -/
def P12126193271574002098.Spec : Prop :=
  ∀ n, P12126193271574002098.a n = (A244118 n : ℚ)

end A244118

/-! ## A244118.P11628770716638497338

`A244119(n)/Δ[A102363(n)]`
-/

namespace A244118.P11628770716638497338
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102363 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244119 n : ℚ) / (f1 (n + 1) - f1 n : ℚ)

end

end A244118.P11628770716638497338

namespace A244118

/-- `A244119(n)/Δ[A102363(n)]` -/
def P11628770716638497338.Spec : Prop :=
  ∀ n, P11628770716638497338.a n = (A244118 n : ℚ)

end A244118

/-!
# A244119: Triangle read by rows: terms of a binomial decomposition of 1 as Sum(k=0..n)T(n,k).

The programs for A244119, the canonical program `A244119.P10716731110203430095` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A244119 has offset 0).

The definition of A244119 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1275 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A244119.P10986650961120399310

`A244118(n)*C(row(n), col(n))`
-/

namespace A244119.P10986650961120399310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244118 n * (Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n) : ℤ)

end

end A244119.P10986650961120399310

namespace A244119

/-- `A244118(n)*C(row(n), col(n))` -/
def P10986650961120399310.Spec : Prop :=
  ∀ n, P10986650961120399310.a n = A244119 n

end A244119

/-! ## A244119.P9985561494788630770

`A007318(n)*A244118(n)`
-/

namespace A244119.P9985561494788630770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A244118 n

end

end A244119.P9985561494788630770

namespace A244119

/-- `A007318(n)*A244118(n)` -/
def P9985561494788630770.Spec : Prop :=
  ∀ n, P9985561494788630770.a n = A244119 n

end A244119

/-! ## A244119.P4608001345069324254

`A091918(n)*A244118(n)`
-/

namespace A244119.P4608001345069324254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091918 n * A244118 n

end

end A244119.P4608001345069324254

namespace A244119

/-- `A091918(n)*A244118(n)` -/
def P4608001345069324254.Spec : Prop :=
  ∀ n, P4608001345069324254.a n = A244119 n

end A244119

/-! ## A244119.P73278740044693162

`A132749(n)*A244118(n)`
-/

namespace A244119.P73278740044693162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132749 n * A244118 n

end

end A244119.P73278740044693162

namespace A244119

/-- `A132749(n)*A244118(n)` -/
def P73278740044693162.Spec : Prop :=
  ∀ n, P73278740044693162.a n = A244119 n

end A244119

/-! ## A244119.P14447667256769190418

`A135227(n)*A244118(n)`
-/

namespace A244119.P14447667256769190418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135227 n * A244118 n

end

end A244119.P14447667256769190418

namespace A244119

/-- `A135227(n)*A244118(n)` -/
def P14447667256769190418.Spec : Prop :=
  ∀ n, P14447667256769190418.a n = A244119 n

end A244119

/-! ## A244119.P13788833175425875996

`A183154(n)*A244118(n)`
-/

namespace A244119.P13788833175425875996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183154 n * A244118 n

end

end A244119.P13788833175425875996

namespace A244119

/-- `A183154(n)*A244118(n)` -/
def P13788833175425875996.Spec : Prop :=
  ∀ n, P13788833175425875996.a n = A244119 n

end A244119

/-! ## A244119.P17556143085215787538

`A206735(n)*A244118(n)`
-/

namespace A244119.P17556143085215787538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206735 n * A244118 n

end

end A244119.P17556143085215787538

namespace A244119

/-- `A206735(n)*A244118(n)` -/
def P17556143085215787538.Spec : Prop :=
  ∀ n, P17556143085215787538.a n = A244119 n

end A244119

/-! ## A244119.P17171603967374923440

`A244132(∑[A035214(n)])/A002260(n+1)*A007318(n)`
-/

namespace A244119.P17171603967374923440
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035214 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244132 (∑ j ∈ Finset.range (n + 1), f1 j).toNat : ℚ) / (A002260 (n + 1) : ℚ) * (A007318 n : ℚ)

end

end A244119.P17171603967374923440

namespace A244119

/-- `A244132(∑[A035214(n)])/A002260(n+1)*A007318(n)` -/
def P17171603967374923440.Spec : Prop :=
  ∀ n, P17171603967374923440.a n = (A244119 n : ℚ)

end A244119

/-! ## A244119.P10716731110203430095

`A033999(A003056(n))*A161628(n)`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A244119

/-- `A033999(A003056(n))*A161628(n)` -/
def P10716731110203430095.Spec : Prop :=
  ∀ n, P10716731110203430095.a n = A244119 n

theorem P10716731110203430095.correct : P10716731110203430095.Spec := by
  intro n
  simp only [A244119]

end A244119

/-!
# A244120: Triangle read by rows: coefficients T(n,k) of a binomial decomposition of n^n as Sum(k=0..n)T(n,k)*binomial(n,k).

The programs for A244120, there is no canonical definition to state claims against.
-/

/-! ## A244120.P3649864679683381112

`A244121(n)/A007318(n)`
-/

namespace A244120.P3649864679683381112
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244121 n : ℚ) / (A007318 n : ℚ)

end

end A244120.P3649864679683381112

/-! ## A244120.P3015203216698565182

`A244121(n)/A091918(n)`
-/

namespace A244120.P3015203216698565182
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244121 n : ℚ) / (A091918 n : ℚ)

end

end A244120.P3015203216698565182

/-! ## A244120.P10101305010354324927

`A244121(n)/A132749(n)`
-/

namespace A244120.P10101305010354324927
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244121 n : ℚ) / (A132749 n : ℚ)

end

end A244120.P10101305010354324927

/-! ## A244120.P8156505429415689482

`A244121(n)/A135227(n)`
-/

namespace A244120.P8156505429415689482
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244121 n : ℚ) / (A135227 n : ℚ)

end

end A244120.P8156505429415689482

/-! ## A244120.P18043415283570395431

`A244121(n)/A183154(n)`
-/

namespace A244120.P18043415283570395431
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244121 n : ℚ) / (A183154 n : ℚ)

end

end A244120.P18043415283570395431

/-! ## A244120.P4704814358468297971

`A244121(n)/Δ[A102363(n)]`
-/

namespace A244120.P4704814358468297971
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102363 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244121 n : ℚ) / (f1 (n + 1) - f1 n : ℚ)

end

end A244120.P4704814358468297971

/-! ## A244120.P17389832918627354778

`2/A028326(n)*A244121(n)`
-/

namespace A244120.P17389832918627354778
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 / (A028326 n : ℚ) * (A244121 n : ℚ)

end

end A244120.P17389832918627354778

/-! ## A244120.P16689761092567807198

`A244121(n)/A014682(A028326(n))`
-/

namespace A244120.P16689761092567807198
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244121 n : ℚ) / (A014682 (A028326 n).toNat : ℚ)

end

end A244120.P16689761092567807198

/-!
# A244121: Triangle read by rows: terms T(n,k) of a binomial decomposition of n^n as Sum(k=0..n)T(n,k).

The programs for A244121, there is no canonical definition to state claims against.
-/

/-! ## A244121.P769671470526977484

`A007318(n)*A244120(n)`
-/

namespace A244121.P769671470526977484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A244120 n

end

end A244121.P769671470526977484

/-! ## A244121.P15973475171192174115

`A091918(n)*A244120(n)`
-/

namespace A244121.P15973475171192174115
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091918 n * A244120 n

end

end A244121.P15973475171192174115

/-! ## A244121.P3498084040979089373

`A132749(n)*A244120(n)`
-/

namespace A244121.P3498084040979089373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132749 n * A244120 n

end

end A244121.P3498084040979089373

/-! ## A244121.P15598699321130587933

`A135227(n)*A244120(n)`
-/

namespace A244121.P15598699321130587933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135227 n * A244120 n

end

end A244121.P15598699321130587933

/-! ## A244121.P4701262083461301899

`A183154(n)*A244120(n)`
-/

namespace A244121.P4701262083461301899
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183154 n * A244120 n

end

end A244121.P4701262083461301899

/-! ## A244121.P7291138713376635582

`A206735(n)*A244120(n)`
-/

namespace A244121.P7291138713376635582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206735 n * A244120 n

end

end A244121.P7291138713376635582

/-! ## A244121.P5903038788008298650

`Δ[A102363(n)]*A244120(n)`
-/

namespace A244121.P5903038788008298650
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102363 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A244120 n

end

end A244121.P5903038788008298650

/-! ## A244121.P15002441370341826936

`A028326(n)/2*A244120(n)`
-/

namespace A244121.P15002441370341826936
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028326 n : ℚ) / 2 * (A244120 n : ℚ)

end

end A244121.P15002441370341826936

/-!
# A244122: Triangle read by rows: coefficients T(n,k) of a binomial decomposition of n^n as Sum(k=0..n)T(n,k)*binomial(n,k).

The programs for A244122, there is no canonical definition to state claims against.
-/

/-! ## A244122.P6047972339701140805

`A244123(n)/A007318(n)`
-/

namespace A244122.P6047972339701140805
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244123 n : ℚ) / (A007318 n : ℚ)

end

end A244122.P6047972339701140805

/-! ## A244122.P17039832157101493227

`A244123(n)/A091918(n)`
-/

namespace A244122.P17039832157101493227
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244123 n : ℚ) / (A091918 n : ℚ)

end

end A244122.P17039832157101493227

/-! ## A244122.P3803651766761311285

`A244123(n)/A132749(n)`
-/

namespace A244122.P3803651766761311285
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244123 n : ℚ) / (A132749 n : ℚ)

end

end A244122.P3803651766761311285

/-! ## A244122.P6945204997366768606

`A244123(n)/A135227(n)`
-/

namespace A244122.P6945204997366768606
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244123 n : ℚ) / (A135227 n : ℚ)

end

end A244122.P6945204997366768606

/-! ## A244122.P9852794305860547169

`A244123(n)/A183154(n)`
-/

namespace A244122.P9852794305860547169
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244123 n : ℚ) / (A183154 n : ℚ)

end

end A244122.P9852794305860547169

/-! ## A244122.P5362577662158235186

`A244123(n)/abs(A108086(n))`
-/

namespace A244122.P5362577662158235186
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244123 n : ℚ) / (|A108086 n| : ℚ)

end

end A244122.P5362577662158235186

/-! ## A244122.P13775437950862229675

`A244123(n)/sqrt(A008459(n))`
-/

namespace A244122.P13775437950862229675
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A244123 n : ℝ) / Real.sqrt (A008459 n : ℝ)

end

end A244122.P13775437950862229675

/-! ## A244122.P9837337796901535893

`2/A028326(n)*A244123(n)`
-/

namespace A244122.P9837337796901535893
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 / (A028326 n : ℚ) * (A244123 n : ℚ)

end

end A244122.P9837337796901535893

/-! ## A244122.P8424854985616334493

`A244123(n)/gcd(A206735(n), A244123(n+1))`
-/

namespace A244122.P8424854985616334493
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244123 n : ℚ) / (Int.gcd (A206735 n) (A244123 (n + 1)) : ℚ)

end

end A244122.P8424854985616334493

/-! ## A244122.P9361063260304865506

`A244123(n)/A078898(A028326(n))`
-/

namespace A244122.P9361063260304865506
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244123 n : ℚ) / (A078898 (A028326 n).toNat : ℚ)

end

end A244122.P9361063260304865506

/-! ## A244122.P13810286301735955206

`A244123(n)/A003602(A109128(n))`
-/

namespace A244122.P13810286301735955206
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244123 n : ℚ) / (A003602 (A109128 n).toNat : ℚ)

end

end A244122.P13810286301735955206

/-!
# A244123: Triangle read by rows: terms T(n,k) of a binomial decomposition of n^n as Sum(k=0..n)T(n,k).

The programs for A244123, there is no canonical definition to state claims against.
-/

/-! ## A244123.P13193762791156399669

`A007318(n)*A244122(n)`
-/

namespace A244123.P13193762791156399669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A244122 n

end

end A244123.P13193762791156399669

/-! ## A244123.P10601929359873131533

`A091918(n)*A244122(n)`
-/

namespace A244123.P10601929359873131533
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091918 n * A244122 n

end

end A244123.P10601929359873131533

/-! ## A244123.P14224578129685436653

`A132749(n)*A244122(n)`
-/

namespace A244123.P14224578129685436653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132749 n * A244122 n

end

end A244123.P14224578129685436653

/-! ## A244123.P15277833532159178921

`A135227(n)*A244122(n)`
-/

namespace A244123.P15277833532159178921
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135227 n * A244122 n

end

end A244123.P15277833532159178921

/-! ## A244123.P3617965767894451096

`A183154(n)*A244122(n)`
-/

namespace A244123.P3617965767894451096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183154 n * A244122 n

end

end A244123.P3617965767894451096

/-! ## A244123.P13930509586633073326

`A206735(n)*A244122(n)`
-/

namespace A244123.P13930509586633073326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206735 n * A244122 n

end

end A244123.P13930509586633073326

/-! ## A244123.P7099961293439006067

`A008619(A132731(n))*A244122(n)`
-/

namespace A244123.P7099961293439006067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A132731 n).toNat * A244122 n

end

end A244123.P7099961293439006067

/-! ## A244123.P4897081900494058599

`A032742(A124927(n))*A244122(n)`
-/

namespace A244123.P4897081900494058599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032742 (A124927 n).toNat * A244122 n

end

end A244123.P4897081900494058599

/-!
# A244124: Triangle read by rows: coefficients T(n,k) of a binomial decomposition of 2^n-1 as Sum(k=0..n)T(n,k)*binomial(n,k).

The programs for A244124, there is no canonical definition to state claims against.
-/

/-! ## A244124.P3604002326611655852

`A244125(n)/A007318(n)`
-/

namespace A244124.P3604002326611655852
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244125 n : ℚ) / (A007318 n : ℚ)

end

end A244124.P3604002326611655852

/-! ## A244124.P16774467719316328017

`A244125(n)/A091918(n)`
-/

namespace A244124.P16774467719316328017
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244125 n : ℚ) / (A091918 n : ℚ)

end

end A244124.P16774467719316328017

/-! ## A244124.P14795305036830502277

`A244125(n)/A132749(n)`
-/

namespace A244124.P14795305036830502277
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244125 n : ℚ) / (A132749 n : ℚ)

end

end A244124.P14795305036830502277

/-! ## A244124.P14509650763876615587

`A244125(n)/A135227(n)`
-/

namespace A244124.P14509650763876615587
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244125 n : ℚ) / (A135227 n : ℚ)

end

end A244124.P14509650763876615587

/-! ## A244124.P17455106591684313723

`A244125(n)/A183154(n)`
-/

namespace A244124.P17455106591684313723
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244125 n : ℚ) / (A183154 n : ℚ)

end

end A244124.P17455106591684313723

/-! ## A244124.P15682897311465471351

`A244125(n)/abs(A130595(n))`
-/

namespace A244124.P15682897311465471351
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244125 n : ℚ) / (|A130595 n| : ℚ)

end

end A244124.P15682897311465471351

/-! ## A244124.P748703371604060805

`2/A028326(n)*A244125(n)`
-/

namespace A244124.P748703371604060805
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 / (A028326 n : ℚ) * (A244125 n : ℚ)

end

end A244124.P748703371604060805

/-! ## A244124.P4353567641240732864

`A244125(n)/A001057(A109128(n))`
-/

namespace A244124.P4353567641240732864
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244125 n : ℚ) / (A001057 (A109128 n).toNat : ℚ)

end

end A244124.P4353567641240732864

/-! ## A244124.P9904284944747410043

`A244125(n)/A142150(A028326(n))`
-/

namespace A244124.P9904284944747410043
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244125 n : ℚ) / (A142150 (A028326 n).toNat : ℚ)

end

end A244124.P9904284944747410043

/-!
# A244125: Triangle read by rows: terms T(n,k) of a binomial decomposition of 2^n-1 as Sum(k=0..n)T(n,k).

The programs for A244125, there is no canonical definition to state claims against.
-/

/-! ## A244125.P9290545590812658693

`A007318(n)*A244124(n)`
-/

namespace A244125.P9290545590812658693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A244124 n

end

end A244125.P9290545590812658693

/-! ## A244125.P6263885894017372523

`A091918(n)*A244124(n)`
-/

namespace A244125.P6263885894017372523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091918 n * A244124 n

end

end A244125.P6263885894017372523

/-! ## A244125.P12424925306493697791

`A132749(n)*A244124(n)`
-/

namespace A244125.P12424925306493697791
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132749 n * A244124 n

end

end A244125.P12424925306493697791

/-! ## A244125.P10972187873215968637

`A135227(n)*A244124(n)`
-/

namespace A244125.P10972187873215968637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135227 n * A244124 n

end

end A244125.P10972187873215968637

/-! ## A244125.P5165945704817429735

`A183154(n)*A244124(n)`
-/

namespace A244125.P5165945704817429735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183154 n * A244124 n

end

end A244125.P5165945704817429735

/-! ## A244125.P6487108658889359745

`A206735(n)*A244124(n)`
-/

namespace A244125.P6487108658889359745
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206735 n * A244124 n

end

end A244125.P6487108658889359745

/-! ## A244125.P1618229917265546624

`sqrt(A008459(n))*A244124(n)`
-/

namespace A244125.P1618229917265546624
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A008459 n : ℝ) * (A244124 n : ℝ)

end

end A244125.P1618229917265546624

/-! ## A244125.P13806354260849662301

`Δ[A102363(n)]*A244124(n)`
-/

namespace A244125.P13806354260849662301
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102363 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A244124 n

end

end A244125.P13806354260849662301

/-! ## A244125.P1089159719620803061

`(A014473(n)+1)*A244124(n)`
-/

namespace A244125.P1089159719620803061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A014473 n + 1) * A244124 n

end

end A244125.P1089159719620803061

/-! ## A244125.P7306439972315449523

`A124927(n)/2*A244124(n)`
-/

namespace A244125.P7306439972315449523
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A124927 n : ℚ) / 2 * (A244124 n : ℚ)

end

end A244125.P7306439972315449523

/-! ## A244125.P17069278033675840712

`A134058(n)/2*A244124(n)`
-/

namespace A244125.P17069278033675840712
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A134058 n : ℚ) / 2 * (A244124 n : ℚ)

end

end A244125.P17069278033675840712

/-! ## A244125.P14764656615486789097

`A074909(A083920(n))*A244124(n)`
-/

namespace A244125.P14764656615486789097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074909 (A083920 n).toNat * A244124 n

end

end A244125.P14764656615486789097

/-! ## A244125.P7717187912082883650

`(A124928(n)-A134058(n))*A244124(n)`
-/

namespace A244125.P7717187912082883650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A124928 n - A134058 n) * A244124 n

end

end A244125.P7717187912082883650

/-! ## A244125.P3070652105286716872

`A014682(A124927(n))*A244124(n)`
-/

namespace A244125.P3070652105286716872
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A124927 n).toNat * A244124 n

end

end A244125.P3070652105286716872

/-! ## A244125.P14322986265814958282

`A014682(A134058(n))*A244124(n)`
-/

namespace A244125.P14322986265814958282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A134058 n).toNat * A244124 n

end

end A244125.P14322986265814958282

/-!
# A244126: Triangle read by rows: coefficients T(n,k) of a binomial decomposition of 2^n-1 as Sum(k=0..n)T(n,k)*binomial(n,k).

The programs for A244126, there is no canonical definition to state claims against.
-/

/-! ## A244126.P2800584857779633131

`A244127(n)/A007318(n)`
-/

namespace A244126.P2800584857779633131
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244127 n : ℚ) / (A007318 n : ℚ)

end

end A244126.P2800584857779633131

/-! ## A244126.P13240363013002427085

`A244127(n)/A091918(n)`
-/

namespace A244126.P13240363013002427085
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244127 n : ℚ) / (A091918 n : ℚ)

end

end A244126.P13240363013002427085

/-! ## A244126.P14210830676345467002

`A244127(n)/A132749(n)`
-/

namespace A244126.P14210830676345467002
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244127 n : ℚ) / (A132749 n : ℚ)

end

end A244126.P14210830676345467002

/-! ## A244126.P4287072872085081014

`A244127(n)/A135227(n)`
-/

namespace A244126.P4287072872085081014
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244127 n : ℚ) / (A135227 n : ℚ)

end

end A244126.P4287072872085081014

/-! ## A244126.P16684618483527790539

`A244127(n)/A183154(n)`
-/

namespace A244126.P16684618483527790539
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244127 n : ℚ) / (A183154 n : ℚ)

end

end A244126.P16684618483527790539

/-! ## A244126.P17231871191128432105

`A244127(n)/Δ[A102363(n)]`
-/

namespace A244126.P17231871191128432105
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102363 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244127 n : ℚ) / (f1 (n + 1) - f1 n : ℚ)

end

end A244126.P17231871191128432105

/-! ## A244126.P16641128602049532786

`A244127(n)/(A014473(n)+1)`
-/

namespace A244126.P16641128602049532786
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244127 n : ℚ) / (A014473 n + 1 : ℚ)

end

end A244126.P16641128602049532786

/-! ## A244126.P10531802468030071979

`A244127(n)/A183158(n)`
-/

namespace A244126.P10531802468030071979
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244127 n : ℚ) / (A183158 n : ℚ)

end

end A244126.P10531802468030071979

/-!
# A244127: Triangle read by rows: terms T(n,k) of a binomial decomposition of 2^n-1 as Sum(k=0..n)T(n,k).

The programs for A244127, there is no canonical definition to state claims against.
-/

/-! ## A244127.P5698331202963995596

`C(row(n), col(n))*A244126(n)`
-/

namespace A244127.P5698331202963995596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n) : ℤ) * A244126 n

end

end A244127.P5698331202963995596

/-! ## A244127.P17539446161430839602

`A007318(n)*A244126(n)`
-/

namespace A244127.P17539446161430839602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A244126 n

end

end A244127.P17539446161430839602

/-! ## A244127.P10477155064132211509

`A091918(n)*A244126(n)`
-/

namespace A244127.P10477155064132211509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091918 n * A244126 n

end

end A244127.P10477155064132211509

/-! ## A244127.P17381714087214099826

`A132749(n)*A244126(n)`
-/

namespace A244127.P17381714087214099826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132749 n * A244126 n

end

end A244127.P17381714087214099826

/-! ## A244127.P8949551049873406672

`A135227(n)*A244126(n)`
-/

namespace A244127.P8949551049873406672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135227 n * A244126 n

end

end A244127.P8949551049873406672

/-! ## A244127.P4721565930779755580

`A183154(n)*A244126(n)`
-/

namespace A244127.P4721565930779755580
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183154 n * A244126 n

end

end A244127.P4721565930779755580

/-! ## A244127.P12860769244882968413

`A206735(n)*A244126(n)`
-/

namespace A244127.P12860769244882968413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206735 n * A244126 n

end

end A244127.P12860769244882968413

/-! ## A244127.P9155435017162899171

`Δ[A102363(n)]*A244126(n)`
-/

namespace A244127.P9155435017162899171
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102363 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A244126 n

end

end A244127.P9155435017162899171

/-! ## A244127.P13530716597968655730

`A124927(n)/2*A244126(n)`
-/

namespace A244127.P13530716597968655730
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A124927 n : ℚ) / 2 * (A244126 n : ℚ)

end

end A244127.P13530716597968655730

/-! ## A244127.P9857901139605690314

`A004525(A124927(n))*A244126(n)`
-/

namespace A244127.P9857901139605690314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A124927 n).toNat * A244126 n

end

end A244127.P9857901139605690314

/-!
# A244128: Triangle read by rows: coefficients T(n,k) of a binomial decomposition of 0^(n-1) as Sum(k=0..n)T(n,k)*binomial(n,k).

The programs for A244128, there is no canonical definition to state claims against.
-/

/-! ## A244128.P6486933500513512292

`A244129(n+1)/A007318(n+1)`
-/

namespace A244128.P6486933500513512292
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244129 (n + 1) : ℚ) / (A007318 (n + 1) : ℚ)

end

end A244128.P6486933500513512292

/-! ## A244128.P17545561520278941796

`A244129(n+1)/A091918(n+1)`
-/

namespace A244128.P17545561520278941796
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244129 (n + 1) : ℚ) / (A091918 (n + 1) : ℚ)

end

end A244128.P17545561520278941796

/-! ## A244128.P2743616112127778103

`A244129(n+1)/A132749(n+1)`
-/

namespace A244128.P2743616112127778103
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244129 (n + 1) : ℚ) / (A132749 (n + 1) : ℚ)

end

end A244128.P2743616112127778103

/-! ## A244128.P6526786642284961348

`A244129(n+1)/A135227(n+1)`
-/

namespace A244128.P6526786642284961348
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244129 (n + 1) : ℚ) / (A135227 (n + 1) : ℚ)

end

end A244128.P6526786642284961348

/-! ## A244128.P9900001131344502653

`A244129(n+1)/abs(A108086(n+1))`
-/

namespace A244128.P9900001131344502653
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244129 (n + 1) : ℚ) / (|A108086 (n + 1)| : ℚ)

end

end A244128.P9900001131344502653

/-! ## A244128.P15564758458395139100

`A244129(n+1)/sqrt(A008459(n+1))`
-/

namespace A244128.P15564758458395139100
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A244129 (n + 1) : ℝ) / Real.sqrt (A008459 (n + 1) : ℝ)

end

end A244128.P15564758458395139100

/-! ## A244128.P14494851635680369795

`A244129(n+1)/A135278(A083920(n))`
-/

namespace A244128.P14494851635680369795
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244129 (n + 1) : ℚ) / (A135278 (A083920 n).toNat : ℚ)

end

end A244128.P14494851635680369795

/-! ## A244128.P18372016070344645519

`A244129(n+1)/A074909(A083920(n+1))`
-/

namespace A244128.P18372016070344645519
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244129 (n + 1) : ℚ) / (A074909 (A083920 (n + 1)).toNat : ℚ)

end

end A244128.P18372016070344645519

/-! ## A244128.P4410070125462742230

`A244129(n+1)/gcd(A199011(n), A244137(n))`
-/

namespace A244128.P4410070125462742230
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244129 (n + 1) : ℚ) / (Int.gcd (A199011 n) (A244137 n) : ℚ)

end

end A244128.P4410070125462742230

/-! ## A244128.P4342373945649935924

`A244129(n+1)/A008619(A109128(n+1))`
-/

namespace A244128.P4342373945649935924
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244129 (n + 1) : ℚ) / (A008619 (A109128 (n + 1)).toNat : ℚ)

end

end A244128.P4342373945649935924

/-!
# A244129: Triangle read by rows: terms of a binomial decomposition of 0^(n-1) as Sum(k=0..n)T(n,k).

The programs for A244129, there is no canonical definition to state claims against.
-/

/-! ## A244129.P8236035359395177473

`A199011(n)*A244128(n+1)`
-/

namespace A244129.P8236035359395177473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199011 n * A244128 (n + 1)

end

end A244129.P8236035359395177473

/-! ## A244129.P4386403171976660853

`A007318(1+n)*A244128(n+1)`
-/

namespace A244129.P4386403171976660853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 (1 + n) * A244128 (n + 1)

end

end A244129.P4386403171976660853

/-! ## A244129.P10683709915502825726

`A132749(n+1)*A244128(n+1)`
-/

namespace A244129.P10683709915502825726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132749 (n + 1) * A244128 (n + 1)

end

end A244129.P10683709915502825726

/-! ## A244129.P6998253822188350663

`A135227(n+1)*A244128(n+1)`
-/

namespace A244129.P6998253822188350663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135227 (n + 1) * A244128 (n + 1)

end

end A244129.P6998253822188350663

/-! ## A244129.P9100202591641983441

`A206735(n+1)*A244128(n+1)`
-/

namespace A244129.P9100202591641983441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206735 (n + 1) * A244128 (n + 1)

end

end A244129.P9100202591641983441

/-! ## A244129.P17191654950576000581

`sqrt(A008459(n+1))*A244128(n+1)`
-/

namespace A244129.P17191654950576000581
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A008459 (n + 1) : ℝ) * (A244128 (n + 1) : ℝ)

end

end A244129.P17191654950576000581

/-! ## A244129.P5268258406976236259

`Δ[A102363(n+1)]*A244128(n+1)`
-/

namespace A244129.P5268258406976236259
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102363 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A244128 (n + 1)

end

end A244129.P5268258406976236259

/-! ## A244129.P16334693019141058120

`A135278(A083920(n))*A244128(n+1)`
-/

namespace A244129.P16334693019141058120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135278 (A083920 n).toNat * A244128 (n + 1)

end

end A244129.P16334693019141058120

/-! ## A244129.P11960039422177474095

`A074909(A083920(n+1))*A244128(n+1)`
-/

namespace A244129.P11960039422177474095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074909 (A083920 (n + 1)).toNat * A244128 (n + 1)

end

end A244129.P11960039422177474095

/-! ## A244129.P2481489702386807719

`A008619(A109128(n+1))*A244128(n+1)`
-/

namespace A244129.P2481489702386807719
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A109128 (n + 1)).toNat * A244128 (n + 1)

end

end A244129.P2481489702386807719

/-!
# A244130: Triangle read by rows: coefficients T(n,k) of a binomial decomposition of n as Sum_{k=0..n} T(n,k)*binomial(n,k).

The programs for A244130, there is no canonical definition to state claims against.
-/

/-! ## A244130.P6804255708370205514

`A244138(A080036(n))/A002260(n+1)`
-/

namespace A244130.P6804255708370205514
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244138 (A080036 n).toNat : ℚ) / (A002260 (n + 1) : ℚ)

end

end A244130.P6804255708370205514

/-! ## A244130.P6592184571858440849

`A244131(n)/A007318(n)`
-/

namespace A244130.P6592184571858440849
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244131 n : ℚ) / (A007318 n : ℚ)

end

end A244130.P6592184571858440849

/-! ## A244130.P10057027386354572594

`A244131(n)/A091918(n)`
-/

namespace A244130.P10057027386354572594
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244131 n : ℚ) / (A091918 n : ℚ)

end

end A244130.P10057027386354572594

/-! ## A244130.P15774929489829503425

`A244131(n)/A132749(n)`
-/

namespace A244130.P15774929489829503425
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244131 n : ℚ) / (A132749 n : ℚ)

end

end A244130.P15774929489829503425

/-! ## A244130.P1503178114936266961

`A244131(n)/A135227(n)`
-/

namespace A244130.P1503178114936266961
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244131 n : ℚ) / (A135227 n : ℚ)

end

end A244130.P1503178114936266961

/-! ## A244130.P312021009145445549

`A244131(n)/A183154(n)`
-/

namespace A244130.P312021009145445549
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244131 n : ℚ) / (A183154 n : ℚ)

end

end A244130.P312021009145445549

/-! ## A244130.P13001246362800068697

`2/A124927(n)*A244131(n)`
-/

namespace A244130.P13001246362800068697
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 / (A124927 n : ℚ) * (A244131 n : ℚ)

end

end A244130.P13001246362800068697

/-! ## A244130.P5208001982738453973

`A244131(n)/A032742(A124927(n))`
-/

namespace A244130.P5208001982738453973
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244131 n : ℚ) / (A032742 (A124927 n).toNat : ℚ)

end

end A244130.P5208001982738453973

/-!
# A244131: Triangle read by rows: terms T(n,k) of a binomial decomposition of n as Sum(k=0..n)T(n,k).

The programs for A244131, there is no canonical definition to state claims against.
-/

/-! ## A244131.P7732502832850428794

`A244130(n)*C(row(n), col(n))`
-/

namespace A244131.P7732502832850428794
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244130 n * (Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n) : ℤ)

end

end A244131.P7732502832850428794

/-! ## A244131.P13995093743085666364

`A007318(n)*A244130(n)`
-/

namespace A244131.P13995093743085666364
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A244130 n

end

end A244131.P13995093743085666364

/-! ## A244131.P16374603312488405421

`A091918(n)*A244130(n)`
-/

namespace A244131.P16374603312488405421
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091918 n * A244130 n

end

end A244131.P16374603312488405421

/-! ## A244131.P5202127342274630121

`A132749(n)*A244130(n)`
-/

namespace A244131.P5202127342274630121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132749 n * A244130 n

end

end A244131.P5202127342274630121

/-! ## A244131.P10161073142275553182

`A135227(n)*A244130(n)`
-/

namespace A244131.P10161073142275553182
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135227 n * A244130 n

end

end A244131.P10161073142275553182

/-! ## A244131.P2334281922999506503

`A183154(n)*A244130(n)`
-/

namespace A244131.P2334281922999506503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183154 n * A244130 n

end

end A244131.P2334281922999506503

/-! ## A244131.P13714684765211736431

`A206735(n)*A244130(n)`
-/

namespace A244131.P13714684765211736431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206735 n * A244130 n

end

end A244131.P13714684765211736431

/-! ## A244131.P11153848249015779387

`A028326(n)/2*A244130(n)`
-/

namespace A244131.P11153848249015779387
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028326 n : ℚ) / 2 * (A244130 n : ℚ)

end

end A244131.P11153848249015779387

/-! ## A244131.P16540416842056946901

`A124928(n)/3*A244130(n)`
-/

namespace A244131.P16540416842056946901
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A124928 n : ℚ) / 3 * (A244130 n : ℚ)

end

end A244131.P16540416842056946901

/-! ## A244131.P6867952514311240657

`A007318(n)/A002260(n+1)*A244138(A080036(n))`
-/

namespace A244131.P6867952514311240657
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007318 n : ℚ) / (A002260 (n + 1) : ℚ) * (A244138 (A080036 n).toNat : ℚ)

end

end A244131.P6867952514311240657

/-! ## A244131.P5078485847001684865

`A004525(A028326(n))*A244130(n)`
-/

namespace A244131.P5078485847001684865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A028326 n).toNat * A244130 n

end

end A244131.P5078485847001684865

/-!
# A244132: Triangle read by rows: coefficients T(n,k) of a binomial decomposition of n as Sum(k=0..n)T(n,k)*binomial(n,k).

The programs for A244132, there is no canonical definition to state claims against.
-/

/-! ## A244132.P9493010059890638439

`A244133(n)/A007318(n)`
-/

namespace A244132.P9493010059890638439
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244133 n : ℚ) / (A007318 n : ℚ)

end

end A244132.P9493010059890638439

/-! ## A244132.P8165963707659866745

`A244133(n)/A091918(n)`
-/

namespace A244132.P8165963707659866745
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244133 n : ℚ) / (A091918 n : ℚ)

end

end A244132.P8165963707659866745

/-! ## A244132.P6309116352289112848

`A244133(n)/A132749(n)`
-/

namespace A244132.P6309116352289112848
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244133 n : ℚ) / (A132749 n : ℚ)

end

end A244132.P6309116352289112848

/-! ## A244132.P14475897288794330823

`A244133(n)/A135227(n)`
-/

namespace A244132.P14475897288794330823
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244133 n : ℚ) / (A135227 n : ℚ)

end

end A244132.P14475897288794330823

/-! ## A244132.P15259776726623670081

`A244133(n)/A183154(n)`
-/

namespace A244132.P15259776726623670081
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244133 n : ℚ) / (A183154 n : ℚ)

end

end A244132.P15259776726623670081

/-! ## A244132.P10942463010374904275

`A244133(n)/abs(A130595(n))`
-/

namespace A244132.P10942463010374904275
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244133 n : ℚ) / (|A130595 n| : ℚ)

end

end A244132.P10942463010374904275

/-! ## A244132.P5642558229564021860

`A244133(n)/Δ[A102363(n)]`
-/

namespace A244132.P5642558229564021860
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102363 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244133 n : ℚ) / (f1 (n + 1) - f1 n : ℚ)

end

end A244132.P5642558229564021860

/-! ## A244132.P12413577319187346946

`A244133(n)/A183158(n)`
-/

namespace A244132.P12413577319187346946
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244133 n : ℚ) / (A183158 n : ℚ)

end

end A244132.P12413577319187346946

/-!
# A244133: Triangle read by rows: terms T(n,k) of a binomial decomposition of n as Sum(k=0..n)T(n,k).

The programs for A244133, there is no canonical definition to state claims against.
-/

/-! ## A244133.P7448639460356164755

`C(row(n), col(n))*A244132(n)`
-/

namespace A244133.P7448639460356164755
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n) : ℤ) * A244132 n

end

end A244133.P7448639460356164755

/-! ## A244133.P6611776221480164242

`A007318(n)*A244132(n)`
-/

namespace A244133.P6611776221480164242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A244132 n

end

end A244133.P6611776221480164242

/-! ## A244133.P15862423547037774887

`A091918(n)*A244132(n)`
-/

namespace A244133.P15862423547037774887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091918 n * A244132 n

end

end A244133.P15862423547037774887

/-! ## A244133.P15256101601375426873

`A132749(n)*A244132(n)`
-/

namespace A244133.P15256101601375426873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132749 n * A244132 n

end

end A244133.P15256101601375426873

/-! ## A244133.P15434427513769102020

`A135227(n)*A244132(n)`
-/

namespace A244133.P15434427513769102020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135227 n * A244132 n

end

end A244133.P15434427513769102020

/-! ## A244133.P16165586953261577707

`A183154(n)*A244132(n)`
-/

namespace A244133.P16165586953261577707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183154 n * A244132 n

end

end A244133.P16165586953261577707

/-! ## A244133.P10483015941389708664

`A206735(n)*A244132(n)`
-/

namespace A244133.P10483015941389708664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206735 n * A244132 n

end

end A244133.P10483015941389708664

/-! ## A244133.P12137637193114244468

`Δ[A102363(n)]*A244132(n)`
-/

namespace A244133.P12137637193114244468
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102363 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A244132 n

end

end A244133.P12137637193114244468

/-! ## A244133.P11229431802823333482

`(A014473(n)+1)*A244132(n)`
-/

namespace A244133.P11229431802823333482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A014473 n + 1) * A244132 n

end

end A244133.P11229431802823333482

/-! ## A244133.P6736487088768544607

`A124927(n)/2*A244132(n)`
-/

namespace A244133.P6736487088768544607
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A124927 n : ℚ) / 2 * (A244132 n : ℚ)

end

end A244133.P6736487088768544607

/-! ## A244133.P4302919238158696915

`A014682(A124927(n))*A244132(n)`
-/

namespace A244133.P4302919238158696915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A124927 n).toNat * A244132 n

end

end A244133.P4302919238158696915

/-! ## A244133.P18432156235015861625

`A008619(A132731(n))*A244132(n)`
-/

namespace A244133.P18432156235015861625
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A132731 n).toNat * A244132 n

end

end A244133.P18432156235015861625

/-!
# A244134: Triangle read by rows: coefficients T(n,k) of a binomial decomposition of n^n as Sum(k=0..n)T(n,k)*binomial(n,k).

The programs for A244134, there is no canonical definition to state claims against.
-/

/-! ## A244134.P4680118002052506853

`A244135(n)/A007318(n)`
-/

namespace A244134.P4680118002052506853
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244135 n : ℚ) / (A007318 n : ℚ)

end

end A244134.P4680118002052506853

/-! ## A244134.P13662238403757294731

`A244135(n)/A091918(n)`
-/

namespace A244134.P13662238403757294731
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244135 n : ℚ) / (A091918 n : ℚ)

end

end A244134.P13662238403757294731

/-! ## A244134.P15057568217261460024

`A244135(n)/A132749(n)`
-/

namespace A244134.P15057568217261460024
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244135 n : ℚ) / (A132749 n : ℚ)

end

end A244134.P15057568217261460024

/-! ## A244134.P7919400202071041971

`A244135(n)/A135227(n)`
-/

namespace A244134.P7919400202071041971
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244135 n : ℚ) / (A135227 n : ℚ)

end

end A244134.P7919400202071041971

/-! ## A244134.P4554877169700558988

`A244135(n)/A183154(n)`
-/

namespace A244134.P4554877169700558988
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244135 n : ℚ) / (A183154 n : ℚ)

end

end A244134.P4554877169700558988

/-! ## A244134.P7204197267075094093

`A244135(n)/Δ[A102363(n)]`
-/

namespace A244134.P7204197267075094093
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102363 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244135 n : ℚ) / (f1 (n + 1) - f1 n : ℚ)

end

end A244134.P7204197267075094093

/-! ## A244134.P17729978891167839904

`2/A028326(n)*A244135(n)`
-/

namespace A244134.P17729978891167839904
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 / (A028326 n : ℚ) * (A244135 n : ℚ)

end

end A244134.P17729978891167839904

/-! ## A244134.P11919778682555868277

`A244135(n)/A004525(A028326(n))`
-/

namespace A244134.P11919778682555868277
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244135 n : ℚ) / (A004525 (A028326 n).toNat : ℚ)

end

end A244134.P11919778682555868277

/-! ## A244134.P8821250640238624135

`A244135(n)/A004525(A124927(n))`
-/

namespace A244134.P8821250640238624135
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244135 n : ℚ) / (A004525 (A124927 n).toNat : ℚ)

end

end A244134.P8821250640238624135

/-!
# A244135: Triangle read by rows: terms T(n,k) of a binomial decomposition of n^n as Sum(k=0..n)T(n,k).

The programs for A244135, there is no canonical definition to state claims against.
-/

/-! ## A244135.P1727702920027614449

`C(row(n), col(n))*A244134(n)`
-/

namespace A244135.P1727702920027614449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n) : ℤ) * A244134 n

end

end A244135.P1727702920027614449

/-! ## A244135.P5624258313648238933

`A007318(n)*A244134(n)`
-/

namespace A244135.P5624258313648238933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A244134 n

end

end A244135.P5624258313648238933

/-! ## A244135.P4086907699286975708

`A091918(n)*A244134(n)`
-/

namespace A244135.P4086907699286975708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091918 n * A244134 n

end

end A244135.P4086907699286975708

/-! ## A244135.P9106620801175327712

`A132749(n)*A244134(n)`
-/

namespace A244135.P9106620801175327712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132749 n * A244134 n

end

end A244135.P9106620801175327712

/-! ## A244135.P6916479509841951802

`A135227(n)*A244134(n)`
-/

namespace A244135.P6916479509841951802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135227 n * A244134 n

end

end A244135.P6916479509841951802

/-! ## A244135.P3975649026142038349

`A183154(n)*A244134(n)`
-/

namespace A244135.P3975649026142038349
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183154 n * A244134 n

end

end A244135.P3975649026142038349

/-! ## A244135.P17691443835158827527

`A206735(n)*A244134(n)`
-/

namespace A244135.P17691443835158827527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206735 n * A244134 n

end

end A244135.P17691443835158827527

/-! ## A244135.P714764100904668612

`Δ[A102363(n)]*A244134(n)`
-/

namespace A244135.P714764100904668612
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102363 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A244134 n

end

end A244135.P714764100904668612

/-! ## A244135.P10713892163752082572

`A074909(A083920(n))*A244134(n)`
-/

namespace A244135.P10713892163752082572
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074909 (A083920 n).toNat * A244134 n

end

end A244135.P10713892163752082572

/-! ## A244135.P6290811087708148291

`A008619(A132731(n))*A244134(n)`
-/

namespace A244135.P6290811087708148291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A132731 n).toNat * A244134 n

end

end A244135.P6290811087708148291

/-!
# A244136: Triangle read by rows: coefficients T(n,k) of a binomial decomposition of n^n as Sum(k=0..n)T(n,k)*binomial(n,k).

The programs for A244136, there is no canonical definition to state claims against.
-/

/-! ## A244136.P15346448007317779942

`A244137(n)/A007318(n)`
-/

namespace A244136.P15346448007317779942
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244137 n : ℚ) / (A007318 n : ℚ)

end

end A244136.P15346448007317779942

/-! ## A244136.P5028907291066627019

`A244137(n)/A091918(n)`
-/

namespace A244136.P5028907291066627019
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244137 n : ℚ) / (A091918 n : ℚ)

end

end A244136.P5028907291066627019

/-! ## A244136.P8761431814004556195

`A244137(n)/A132749(n)`
-/

namespace A244136.P8761431814004556195
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244137 n : ℚ) / (A132749 n : ℚ)

end

end A244136.P8761431814004556195

/-! ## A244136.P16761442650341894576

`A244137(n)/A135227(n)`
-/

namespace A244136.P16761442650341894576
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244137 n : ℚ) / (A135227 n : ℚ)

end

end A244136.P16761442650341894576

/-! ## A244136.P15251241329175629963

`A244137(n)/A183154(n)`
-/

namespace A244136.P15251241329175629963
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244137 n : ℚ) / (A183154 n : ℚ)

end

end A244136.P15251241329175629963

/-! ## A244136.P3382362927222877216

`A244137(n)/sqrt(A008459(n))`
-/

namespace A244136.P3382362927222877216
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A244137 n : ℝ) / Real.sqrt (A008459 n : ℝ)

end

end A244136.P3382362927222877216

/-! ## A244136.P3771261046668332570

`A244137(n)/Δ[A102363(n)]`
-/

namespace A244136.P3771261046668332570
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102363 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244137 n : ℚ) / (f1 (n + 1) - f1 n : ℚ)

end

end A244136.P3771261046668332570

/-! ## A244136.P12469951949157204153

`A244137(n)/A074909(A083920(n))`
-/

namespace A244136.P12469951949157204153
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244137 n : ℚ) / (A074909 (A083920 n).toNat : ℚ)

end

end A244136.P12469951949157204153

/-! ## A244136.P14872689546253433140

`A244137(n)/A004525(A124927(n))`
-/

namespace A244136.P14872689546253433140
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244137 n : ℚ) / (A004525 (A124927 n).toNat : ℚ)

end

end A244136.P14872689546253433140

/-! ## A244136.P3577700497222776708

`A244137(n)/A004525(A134058(n))`
-/

namespace A244136.P3577700497222776708
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244137 n : ℚ) / (A004525 (A134058 n).toNat : ℚ)

end

end A244136.P3577700497222776708

/-!
# A244137: Triangle read by rows: terms T(n,k) of a binomial decomposition of n^n as Sum(k=0..n)T(n,k).

The programs for A244137, there is no canonical definition to state claims against.
-/

/-! ## A244137.P12595346115299049300

`C(row(n), col(n))*A244136(n)`
-/

namespace A244137.P12595346115299049300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n) : ℤ) * A244136 n

end

end A244137.P12595346115299049300

/-! ## A244137.P2686224726216085762

`A007318(n)*A244136(n)`
-/

namespace A244137.P2686224726216085762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A244136 n

end

end A244137.P2686224726216085762

/-! ## A244137.P2878143790625536656

`A091918(n)*A244136(n)`
-/

namespace A244137.P2878143790625536656
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091918 n * A244136 n

end

end A244137.P2878143790625536656

/-! ## A244137.P13826352684633832752

`A132749(n)*A244136(n)`
-/

namespace A244137.P13826352684633832752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132749 n * A244136 n

end

end A244137.P13826352684633832752

/-! ## A244137.P9729808409751713311

`A135227(n)*A244136(n)`
-/

namespace A244137.P9729808409751713311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135227 n * A244136 n

end

end A244137.P9729808409751713311

/-! ## A244137.P2833402861661789643

`A183154(n)*A244136(n)`
-/

namespace A244137.P2833402861661789643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183154 n * A244136 n

end

end A244137.P2833402861661789643

/-! ## A244137.P14616768003075442251

`A206735(n)*A244136(n)`
-/

namespace A244137.P14616768003075442251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206735 n * A244136 n

end

end A244137.P14616768003075442251

/-! ## A244137.P7707473934080534647

`abs(A130595(n)*A244136(n))`
-/

namespace A244137.P7707473934080534647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A130595 n * A244136 n|

end

end A244137.P7707473934080534647

/-! ## A244137.P9559889462600955866

`(A285118(n)+A285116(n))*A244136(n)`
-/

namespace A244137.P9559889462600955866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A285118 n + A285116 n) * A244136 n

end

end A244137.P9559889462600955866

/-! ## A244137.P3141226669662566680

`A026741(A134058(n))*A244136(n)`
-/

namespace A244137.P3141226669662566680
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 (A134058 n).toNat * A244136 n

end

end A244137.P3141226669662566680

/-!
# A244138: Triangle read by rows: coefficients T(n,k) of a binomial decomposition of n*(n-1) as Sum(k=0..n)T(n,k)*binomial(n,k).

The programs for A244138, there is no canonical definition to state claims against.
-/

/-! ## A244138.P2161624357774178372

`A244130(n-(1-char[C(n, 2)]))`
-/

namespace A244138.P2161624357774178372
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244130 ((n : ℤ) - (1 - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ))).toNat

end

end A244138.P2161624357774178372

/-! ## A244138.P10618077366599504551

`A244139(n)/A007318(n)`
-/

namespace A244138.P10618077366599504551
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244139 n : ℚ) / (A007318 n : ℚ)

end

end A244138.P10618077366599504551

/-! ## A244138.P406359117554344414

`A244139(n)/A091918(n)`
-/

namespace A244138.P406359117554344414
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244139 n : ℚ) / (A091918 n : ℚ)

end

end A244138.P406359117554344414

/-! ## A244138.P7158439918286444439

`A244139(n)/A132749(n)`
-/

namespace A244138.P7158439918286444439
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244139 n : ℚ) / (A132749 n : ℚ)

end

end A244138.P7158439918286444439

/-! ## A244138.P7800297508304995790

`A244139(n)/A135227(n)`
-/

namespace A244138.P7800297508304995790
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244139 n : ℚ) / (A135227 n : ℚ)

end

end A244138.P7800297508304995790

/-! ## A244138.P9457757380001334127

`A244139(n)/A183154(n)`
-/

namespace A244138.P9457757380001334127
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244139 n : ℚ) / (A183154 n : ℚ)

end

end A244138.P9457757380001334127

/-! ## A244138.P11009961067566054872

`2/A028326(n)*A244139(n)`
-/

namespace A244138.P11009961067566054872
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 / (A028326 n : ℚ) * (A244139 n : ℚ)

end

end A244138.P11009961067566054872

/-! ## A244138.P11998618801930798888

`A244139(n)/A110654(A028326(n))`
-/

namespace A244138.P11998618801930798888
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244139 n : ℚ) / (A110654 (A028326 n).toNat : ℚ)

end

end A244138.P11998618801930798888

/-! ## A244138.P2706200955452434579

`A244139(n)/A008619(A132752(n))`
-/

namespace A244138.P2706200955452434579
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244139 n : ℚ) / (A008619 (A132752 n).toNat : ℚ)

end

end A244138.P2706200955452434579

/-! ## A244138.P8831308701812851429

`A244139(n)/A183158(n)`
-/

namespace A244138.P8831308701812851429
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244139 n : ℚ) / (A183158 n : ℚ)

end

end A244138.P8831308701812851429

/-!
# A244139: Triangle read by rows: terms T(n,k) of a binomial decomposition of n*(n-1) as Sum(k=0..n)T(n,k).

The programs for A244139, there is no canonical definition to state claims against.
-/

/-! ## A244139.P7174787140506722351

`A007318(n)*A244138(n)`
-/

namespace A244139.P7174787140506722351
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A244138 n

end

end A244139.P7174787140506722351

/-! ## A244139.P2121911003828177231

`A091918(n)*A244138(n)`
-/

namespace A244139.P2121911003828177231
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091918 n * A244138 n

end

end A244139.P2121911003828177231

/-! ## A244139.P16159361182896956562

`A132749(n)*A244138(n)`
-/

namespace A244139.P16159361182896956562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132749 n * A244138 n

end

end A244139.P16159361182896956562

/-! ## A244139.P887498071624223255

`A135227(n)*A244138(n)`
-/

namespace A244139.P887498071624223255
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135227 n * A244138 n

end

end A244139.P887498071624223255

/-! ## A244139.P1446123832312324434

`A183154(n)*A244138(n)`
-/

namespace A244139.P1446123832312324434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183154 n * A244138 n

end

end A244139.P1446123832312324434

/-! ## A244139.P15830002079544006487

`A206735(n)*A244138(n)`
-/

namespace A244139.P15830002079544006487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206735 n * A244138 n

end

end A244139.P15830002079544006487

/-! ## A244139.P8470646567227873535

`sqrt(A008459(n))*A244138(n)`
-/

namespace A244139.P8470646567227873535
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A008459 n : ℝ) * (A244138 n : ℝ)

end

end A244139.P8470646567227873535

/-! ## A244139.P16967401090018891873

`A028326(n)/2*A244138(n)`
-/

namespace A244139.P16967401090018891873
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028326 n : ℚ) / 2 * (A244138 n : ℚ)

end

end A244139.P16967401090018891873

/-! ## A244139.P18249007569785799047

`A014682(A028326(n))*A244138(n)`
-/

namespace A244139.P18249007569785799047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A028326 n).toNat * A244138 n

end

end A244139.P18249007569785799047

/-! ## A244139.P4907295878983431371

`A183158(n)*A244138(n)`
-/

namespace A244139.P4907295878983431371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183158 n * A244138 n

end

end A244139.P4907295878983431371

/-!
# A244140: Triangle read by rows: coefficients T(n,k) of a binomial decomposition of n*(-1)^n as Sum(k=0..n)T(n,k)*binomial(n,k).

The programs for A244140, there is no canonical definition to state claims against.
-/

/-! ## A244140.P14486263185849996673

`A244141(n)/A007318(n)`
-/

namespace A244140.P14486263185849996673
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244141 n : ℚ) / (A007318 n : ℚ)

end

end A244140.P14486263185849996673

/-! ## A244140.P4721616708225876591

`A244141(n)/A091918(n)`
-/

namespace A244140.P4721616708225876591
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244141 n : ℚ) / (A091918 n : ℚ)

end

end A244140.P4721616708225876591

/-! ## A244140.P13427483886145136953

`A244141(n)/A132749(n)`
-/

namespace A244140.P13427483886145136953
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244141 n : ℚ) / (A132749 n : ℚ)

end

end A244140.P13427483886145136953

/-! ## A244140.P7124456733776849856

`A244141(n)/A135227(n)`
-/

namespace A244140.P7124456733776849856
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244141 n : ℚ) / (A135227 n : ℚ)

end

end A244140.P7124456733776849856

/-! ## A244140.P10815126852567573530

`A244141(n)/A183154(n)`
-/

namespace A244140.P10815126852567573530
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244141 n : ℚ) / (A183154 n : ℚ)

end

end A244140.P10815126852567573530

/-! ## A244140.P15404675588983121223

`A244141(n)/abs(A130595(n))`
-/

namespace A244140.P15404675588983121223
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244141 n : ℚ) / (|A130595 n| : ℚ)

end

end A244140.P15404675588983121223

/-! ## A244140.P4295089772673684986

`A244141(n)/sqrt(A008459(n))`
-/

namespace A244140.P4295089772673684986
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A244141 n : ℝ) / Real.sqrt (A008459 n : ℝ)

end

end A244140.P4295089772673684986

/-! ## A244140.P5746953424797758356

`A244141(n)/Δ[A102363(n)]`
-/

namespace A244140.P5746953424797758356
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102363 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244141 n : ℚ) / (f1 (n + 1) - f1 n : ℚ)

end

end A244140.P5746953424797758356

/-! ## A244140.P10553199104149259732

`2/A028326(n)*A244141(n)`
-/

namespace A244140.P10553199104149259732
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 / (A028326 n : ℚ) * (A244141 n : ℚ)

end

end A244140.P10553199104149259732

/-! ## A244140.P3845887877777135110

`2/A124927(n)*A244141(n)`
-/

namespace A244140.P3845887877777135110
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 / (A124927 n : ℚ) * (A244141 n : ℚ)

end

end A244140.P3845887877777135110

/-! ## A244140.P12487598182980186049

`A244141(n)/A074909(A083920(n))`
-/

namespace A244140.P12487598182980186049
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244141 n : ℚ) / (A074909 (A083920 n).toNat : ℚ)

end

end A244140.P12487598182980186049

/-! ## A244140.P8441890510927882318

`A244141(n)/A014682(A124927(n))`
-/

namespace A244140.P8441890510927882318
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244141 n : ℚ) / (A014682 (A124927 n).toNat : ℚ)

end

end A244140.P8441890510927882318

/-! ## A244140.P14864234504796759529

`A244141(n)/A004525(A028326(n))`
-/

namespace A244140.P14864234504796759529
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244141 n : ℚ) / (A004525 (A028326 n).toNat : ℚ)

end

end A244140.P14864234504796759529

/-!
# A244141: Triangle read by rows: terms T(n,k) of a binomial decomposition of n*(-1)^n as Sum(k=0..n)T(n,k).

The programs for A244141, there is no canonical definition to state claims against.
-/

/-! ## A244141.P7463318012660053633

`C(row(n), col(n))*A244140(n)`
-/

namespace A244141.P7463318012660053633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n) : ℤ) * A244140 n

end

end A244141.P7463318012660053633

/-! ## A244141.P16850338617802036512

`A007318(n)*A244140(n)`
-/

namespace A244141.P16850338617802036512
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A244140 n

end

end A244141.P16850338617802036512

/-! ## A244141.P18290262896885912492

`A091918(n)*A244140(n)`
-/

namespace A244141.P18290262896885912492
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091918 n * A244140 n

end

end A244141.P18290262896885912492

/-! ## A244141.P1596406273718358076

`A132749(n)*A244140(n)`
-/

namespace A244141.P1596406273718358076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132749 n * A244140 n

end

end A244141.P1596406273718358076

/-! ## A244141.P4176875681198236139

`A135227(n)*A244140(n)`
-/

namespace A244141.P4176875681198236139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135227 n * A244140 n

end

end A244141.P4176875681198236139

/-! ## A244141.P9137890469519709065

`A183154(n)*A244140(n)`
-/

namespace A244141.P9137890469519709065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183154 n * A244140 n

end

end A244141.P9137890469519709065

/-! ## A244141.P15747740845162898198

`A206735(n)*A244140(n)`
-/

namespace A244141.P15747740845162898198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206735 n * A244140 n

end

end A244141.P15747740845162898198

/-! ## A244141.P3164286884899540724

`Δ[A102363(n)]*A244140(n)`
-/

namespace A244141.P3164286884899540724
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102363 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A244140 n

end

end A244141.P3164286884899540724

/-! ## A244141.P9805090201835571593

`A028326(n)/2*A244140(n)`
-/

namespace A244141.P9805090201835571593
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028326 n : ℚ) / 2 * (A244140 n : ℚ)

end

end A244141.P9805090201835571593

/-! ## A244141.P7475822411315948058

`A110654(A028326(n))*A244140(n)`
-/

namespace A244141.P7475822411315948058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 (A028326 n).toNat * A244140 n

end

end A244141.P7475822411315948058

/-!
# A244142: Triangle read by rows: coefficients T(n,k) of a binomial decomposition of n as Sum(k=0..n)T(n,k)*binomial(n,k).

The programs for A244142, there is no canonical definition to state claims against.
-/

/-! ## A244142.P4194019818116625398

`A244143(n)/A007318(n)`
-/

namespace A244142.P4194019818116625398
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244143 n : ℚ) / (A007318 n : ℚ)

end

end A244142.P4194019818116625398

/-! ## A244142.P7684183014972054835

`A244143(n)/A091918(n)`
-/

namespace A244142.P7684183014972054835
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244143 n : ℚ) / (A091918 n : ℚ)

end

end A244142.P7684183014972054835

/-! ## A244142.P7293995808217557536

`A244143(n)/A132749(n)`
-/

namespace A244142.P7293995808217557536
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244143 n : ℚ) / (A132749 n : ℚ)

end

end A244142.P7293995808217557536

/-! ## A244142.P17695666512918251595

`A244143(n)/A135227(n)`
-/

namespace A244142.P17695666512918251595
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244143 n : ℚ) / (A135227 n : ℚ)

end

end A244142.P17695666512918251595

/-! ## A244142.P3760359788903324583

`A244143(n)/A183154(n)`
-/

namespace A244142.P3760359788903324583
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244143 n : ℚ) / (A183154 n : ℚ)

end

end A244142.P3760359788903324583

/-! ## A244142.P13456670409701470966

`A244143(n)/sqrt(A008459(n))`
-/

namespace A244142.P13456670409701470966
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A244143 n : ℝ) / Real.sqrt (A008459 n : ℝ)

end

end A244142.P13456670409701470966

/-! ## A244142.P13344625662646576170

`A244143(n)/Δ[A102363(n)]`
-/

namespace A244142.P13344625662646576170
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102363 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244143 n : ℚ) / (f1 (n + 1) - f1 n : ℚ)

end

end A244142.P13344625662646576170

/-! ## A244142.P16112239023909120370

`A244143(n)/A183158(n)`
-/

namespace A244142.P16112239023909120370
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244143 n : ℚ) / (A183158 n : ℚ)

end

end A244142.P16112239023909120370

/-!
# A244143: Triangle read by rows: terms T(n,k) of a binomial decomposition of n as Sum(k=0..n)T(n,k).

The programs for A244143, there is no canonical definition to state claims against.
-/

/-! ## A244143.P17520314936576458655

`A007318(n)*A244142(n)`
-/

namespace A244143.P17520314936576458655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A244142 n

end

end A244143.P17520314936576458655

/-! ## A244143.P15360792656450023075

`A091918(n)*A244142(n)`
-/

namespace A244143.P15360792656450023075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091918 n * A244142 n

end

end A244143.P15360792656450023075

/-! ## A244143.P8884606708416975492

`A132749(n)*A244142(n)`
-/

namespace A244143.P8884606708416975492
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132749 n * A244142 n

end

end A244143.P8884606708416975492

/-! ## A244143.P16833151173799692733

`A135227(n)*A244142(n)`
-/

namespace A244143.P16833151173799692733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135227 n * A244142 n

end

end A244143.P16833151173799692733

/-! ## A244143.P8110774937704811285

`A183154(n)*A244142(n)`
-/

namespace A244143.P8110774937704811285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183154 n * A244142 n

end

end A244143.P8110774937704811285

/-! ## A244143.P607330656149375332

`A206735(n)*A244142(n)`
-/

namespace A244143.P607330656149375332
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206735 n * A244142 n

end

end A244143.P607330656149375332

/-! ## A244143.P4885044306979926060

`sqrt(A008459(n))*A244142(n)`
-/

namespace A244143.P4885044306979926060
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A008459 n : ℝ) * (A244142 n : ℝ)

end

end A244143.P4885044306979926060

/-! ## A244143.P16026608614303901835

`Δ[A102363(n)]*A244142(n)`
-/

namespace A244143.P16026608614303901835
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102363 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A244142 n

end

end A244143.P16026608614303901835

/-! ## A244143.P10236242353936858631

`A124927(n)/2*A244142(n)`
-/

namespace A244143.P10236242353936858631
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A124927 n : ℚ) / 2 * (A244142 n : ℚ)

end

end A244143.P10236242353936858631

/-! ## A244143.P8553252925156620001

`A026741(A124927(n))*A244142(n)`
-/

namespace A244143.P8553252925156620001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 (A124927 n).toNat * A244142 n

end

end A244143.P8553252925156620001

/-!
# A244145: Number of positive integers k less than n such that the symmetric representation of sigma(k) is contiguous (shares a line border) with the symmetric representation of sigma(n).

The programs for A244145, there is no canonical definition to state claims against.
-/

/-! ## A244145.P6857334413991158238

`A369164(A130656(n+1))`
-/

namespace A244145.P6857334413991158238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369164 (A130656 (n + 1)).toNat

end

end A244145.P6857334413991158238

/-! ## A244145.P12002175856583312240

`A001221(∑[gcd(n, A146051(n+3))])`
-/

namespace A244145.P12002175856583312240
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n : ℤ) (A146051 (n + 3))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A244145.P12002175856583312240

/-! ## A244145.P13126842494811519880

`floor(A000203(n+1)/A156081(3*n+5))`
-/

namespace A244145.P13126842494811519880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A000203 (n + 1) : ℚ) / (A156081 (3 * n + 5) : ℚ)⌋

end

end A244145.P13126842494811519880

/-! ## A244145.P9675957239871329982

`row(A066376(n+1)%A164333(2*n+5))`
-/

namespace A244145.P9675957239871329982
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (Int.tmod (A066376 (n + 1)) (A164333 (2 * n + 5))).toNat

end

end A244145.P9675957239871329982

/-! ## A244145.P4339195430139160236

`gcd(A293538(n+1), A375272(n+1))`
-/

namespace A244145.P4339195430139160236
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A293538 (n + 1)) (A375272 (n + 1))

end

end A244145.P4339195430139160236

/-!
# A244146: Primes of the form x^2 + x*y + y^2 with x, y primes.

The programs for A244146, there is no canonical definition to state claims against.
-/

/-! ## A244146.P901273068651176620

`p?[A349986(n+1)]`
-/

namespace A244146.P901273068651176620
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349986 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A244146.P901273068651176620

/-! ## A244146.P14169416028673770493

`p?[record[A349986(A291769(n))]]`
-/

namespace A244146.P14169416028673770493
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349986 (A291769 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A244146.P14169416028673770493

/-! ## A244146.P6158856127124556810

`p?[record[A349986(A133310(n))]]`
-/

namespace A244146.P6158856127124556810
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349986 (A133310 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A244146.P6158856127124556810

/-! ## A244146.P11903853550647672096

`record[p?[A349986(A052938(n))]]`
-/

namespace A244146.P11903853550647672096
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349986 (A052938 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A244146.P11903853550647672096

/-! ## A244146.P14116104398444108070

`∩[A002476(n+1), A349986(n+1)]`
-/

namespace A244146.P14116104398444108070
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002476 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349986 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A244146.P14116104398444108070

/-! ## A244146.P4824423411069818433

`∩[A007645(n+1), A349986(n+1)]`
-/

namespace A244146.P4824423411069818433
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007645 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349986 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A244146.P4824423411069818433

/-! ## A244146.P5139609447184532838

`∩[A045331(n+1), A349986(n+1)]`
-/

namespace A244146.P5139609447184532838
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045331 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349986 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A244146.P5139609447184532838

/-! ## A244146.P17560429211694895340

`∩[A045375(n+1), A349986(n+1)]`
-/

namespace A244146.P17560429211694895340
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045375 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349986 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A244146.P17560429211694895340

/-! ## A244146.P6283117308764277313

`∩[A123365(n+1), A349986(n+1)]`
-/

namespace A244146.P6283117308764277313
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123365 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349986 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A244146.P6283117308764277313

/-! ## A244146.P2099750723854511846

`∩[A279815(n+1), A349986(n+1)]`
-/

namespace A244146.P2099750723854511846
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279815 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349986 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A244146.P2099750723854511846

/-! ## A244146.P6037505366615812078

`∩[A055664(n+1), A349986(n+1)]`
-/

namespace A244146.P6037505366615812078
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055664 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349986 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A244146.P6037505366615812078

/-! ## A244146.P6311463545184039957

`∩[A073485(n+1), A349986(n+1)]`
-/

namespace A244146.P6311463545184039957
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073485 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349986 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A244146.P6311463545184039957

/-! ## A244146.P7303261649076982181

`∩[A164318(n+1), A349986(n+1)]`
-/

namespace A244146.P7303261649076982181
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164318 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349986 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A244146.P7303261649076982181

/-! ## A244146.P1513838155064084095

`∩[A349986(n+1), A380468(n+1)]`
-/

namespace A244146.P1513838155064084095
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349986 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380468 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A244146.P1513838155064084095

/-! ## A244146.P3619948187344248756

`∩[A040116(n+1), A349986(n+1)]`
-/

namespace A244146.P3619948187344248756
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040116 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349986 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A244146.P3619948187344248756

/-! ## A244146.P3836786846673751730

`∩[A325143(n+1), A349986(n+1)]`
-/

namespace A244146.P3836786846673751730
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325143 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349986 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A244146.P3836786846673751730

/-! ## A244146.P11201942215437877481

`∩[A059500(n+1), A349986(n+1)]`
-/

namespace A244146.P11201942215437877481
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059500 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349986 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A244146.P11201942215437877481

/-! ## A244146.P6657948016393743704

`∩[A058501(n+1), A349986(n+1)]`
-/

namespace A244146.P6657948016393743704
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058501 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349986 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A244146.P6657948016393743704

/-! ## A244146.P3094355383020177462

`∩[A140557(n+1), A349986(n+1)]`
-/

namespace A244146.P3094355383020177462
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140557 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349986 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A244146.P3094355383020177462

/-! ## A244146.P13960544344278085469

`∩[A167464(n+1), A349986(n+1)]`
-/

namespace A244146.P13960544344278085469
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167464 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349986 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A244146.P13960544344278085469

/-!
# A244147: Number of hexagons (side length 1) that intersect the circumference of a circle of radius n centered at a lattice point.

The programs for A244147, there is no canonical definition to state claims against.
-/

/-! ## A244147.P12064248876465695103

`∑[A020639(A060996(n))+1]`
-/

namespace A244147.P12064248876465695103
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A060996 n).toNat + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A244147.P12064248876465695103

/-! ## A244147.P5218421318916415787

`∑[lcm(3, A001221(A057415(n)))]`
-/

namespace A244147.P5218421318916415787
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 3 (A001221 (A057415 (n + 13)).toNat)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A244147.P5218421318916415787

/-! ## A244147.P1919158276994465342

`lt[A035377(A005047(n+1)), A035377(n)]`
-/

namespace A244147.P1919158276994465342
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035377 (A005047 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035377 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A244147.P1919158276994465342

/-! ## A244147.P15436150356017475046

`lt[A100402(n), A130196(A005047(n+1))]`
-/

namespace A244147.P15436150356017475046
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100402 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130196 (A005047 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A244147.P15436150356017475046

/-! ## A244147.P7799830118900881441

`lt[A130196(n), A130196(A005047(n+1))]`
-/

namespace A244147.P7799830118900881441
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130196 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130196 (A005047 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A244147.P7799830118900881441

/-!
# A244149: a(n) = 2*(n*denominator(((n-1)*(n^2)+2^(n+1)-4)/(2*n))-n)/n+1.

The programs for A244149, the canonical program `A244149.P42596727420393069` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A244149 has offset 1).

The definition of A244149 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A244149.P13258913034773077634

`2*A159353(1+n)-1`
-/

namespace A244149.P13258913034773077634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A159353 (1 + n) - 1

end

end A244149.P13258913034773077634

namespace A244149

/-- `2*A159353(1+n)-1` -/
def P13258913034773077634.Spec : Prop :=
  ∀ n, P13258913034773077634.a n = A244149 (n + 1)

end A244149

/-! ## A244149.P42596727420393069

`floor(Δ[n²]/A214606(n+1))`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A244149

/-- `floor(Δ[n²]/A214606(n+1))` -/
def P42596727420393069.Spec : Prop :=
  ∀ n, P42596727420393069.a n = A244149 (n + 1)

theorem P42596727420393069.correct : P42596727420393069.Spec := by
  intro n
  simp only [A244149, Nat.add_sub_cancel]

end A244149

/-! ## A244149.P9107688332314921176

`A004273(A159353(n+1))`
-/

namespace A244149.P9107688332314921176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 (A159353 (n + 1)).toNat

end

end A244149.P9107688332314921176

namespace A244149

/-- `A004273(A159353(n+1))` -/
def P9107688332314921176.Spec : Prop :=
  ∀ n, P9107688332314921176.a n = A244149 (n + 1)

end A244149

/-! ## A244149.P2120500919174191944

`A005408(A159353(n+1)-1)`
-/

namespace A244149.P2120500919174191944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 (A159353 (n + 1) - 1).toNat

end

end A244149.P2120500919174191944

namespace A244149

/-- `A005408(A159353(n+1)-1)` -/
def P2120500919174191944.Spec : Prop :=
  ∀ n, P2120500919174191944.a n = A244149 (n + 1)

end A244149

/-! ## A244149.P5559947005619190300

`2*(n+1)/gcd(n+1, 1-∑[2^n])-1`
-/

namespace A244149.P5559947005619190300
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 * ((n + 1 : ℚ) / (Int.gcd (n + 1 : ℤ) (1 - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)) : ℚ)) - 1

end

end A244149.P5559947005619190300

namespace A244149

/-- `2*(n+1)/gcd(n+1, 1-∑[2^n])-1` -/
def P5559947005619190300.Spec : Prop :=
  ∀ n, P5559947005619190300.a n = (A244149 (n + 1) : ℚ)

end A244149

/-! ## A244149.P9449240232079945681

`A005408((n+1)/gcd(n+1, 1-∑[2^n])-1)`
-/

namespace A244149.P9449240232079945681
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (Int.gcd (n + 1 : ℤ) (1 - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)) : ℚ) - 1)).toNat

end

end A244149.P9449240232079945681

namespace A244149

/-- `A005408((n+1)/gcd(n+1, 1-∑[2^n])-1)` -/
def P9449240232079945681.Spec : Prop :=
  ∀ n, P9449240232079945681.a n = A244149 (n + 1)

end A244149

/-! ## A244149.P6956363490454941443

`A001650(A159353(n+1)²)`
-/

namespace A244149.P6956363490454941443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001650 (A159353 (n + 1) ^ 2).toNat

end

end A244149.P6956363490454941443

namespace A244149

/-- `A001650(A159353(n+1)²)` -/
def P6956363490454941443.Spec : Prop :=
  ∀ n, P6956363490454941443.a n = A244149 (n + 1)

end A244149

/-! ## A244149.P8189262649021491164

`A175019(A159353(n+1)²)`
-/

namespace A244149.P8189262649021491164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175019 (A159353 (n + 1) ^ 2).toNat

end

end A244149.P8189262649021491164

namespace A244149

/-- `A175019(A159353(n+1)²)` -/
def P8189262649021491164.Spec : Prop :=
  ∀ n, P8189262649021491164.a n = A244149 (n + 1)

end A244149

/-! ## A244149.P2183572384377795343

`A253580(A159353(n+1)²)`
-/

namespace A244149.P2183572384377795343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253580 (A159353 (n + 1) ^ 2).toNat

end

end A244149.P2183572384377795343

namespace A244149

/-- `A253580(A159353(n+1)²)` -/
def P2183572384377795343.Spec : Prop :=
  ∀ n, P2183572384377795343.a n = A244149 (n + 1)

end A244149

/-!
# A244151: 0-additive sequence: start with a(1) = 2; thereafter, a(n) = smallest number not already in sequence which is not the sum of any previous two terms.

The programs for A244151, the canonical program `A244151.P10576933062632127694` is in `Seq.B000.C038`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A244151 has offset 1).

The definition of A244151 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A244151.P15343159834131608976

`ogf((2+x-x^2+3x^3+x^5)/(1-x-x^2+x^3))`
-/

namespace A244151.P15343159834131608976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 1, -1, 3, 0, 1] [1, -1, -1, 1] n

end

end A244151.P15343159834131608976

namespace A244151

/-- `ogf((2+x-x^2+3x^3+x^5)/(1-x-x^2+x^3))` -/
def P15343159834131608976.Spec : Prop :=
  ∀ n, P15343159834131608976.a n = A244151 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P15343159834131608976.correct : P15343159834131608976.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A244151, Nat.add_sub_cancel, A244151.P15343159834131608976.a, A244151.P10576933062632127694.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A244151

/-! ## A244151.P10576933062632127694

`a(n-1)+a(n-2)-a(n-3)` with `a(0)=2, a(1)=3, a(2)=4, a(3)=8, a(4)=9, a(5)=14`

The canonical program, it is in `Seq.B000.C038`.
-/

namespace A244151

/-- `a(n-1)+a(n-2)-a(n-3)` -/
def P10576933062632127694.Spec : Prop :=
  ∀ n, P10576933062632127694.a n = A244151 (n + 1)

theorem P10576933062632127694.correct : P10576933062632127694.Spec := by
  intro n
  simp only [A244151, Nat.add_sub_cancel]

end A244151

/-! ## A244151.P3900343812735218838

`a(n-2)+6` with `a(0)=2, a(1)=3, a(2)=4, a(3)=8, a(4)=9`
-/

namespace A244151.P3900343812735218838
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 3, 4, 8, 9] fun n a =>
  a (n - 2) + 6

end

end A244151.P3900343812735218838

namespace A244151

/-- `a(n-2)+6` -/
def P3900343812735218838.Spec : Prop :=
  ∀ n, (P3900343812735218838.a n : ℤ) = A244151 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P3900343812735218838.correct : P3900343812735218838.Spec := by
  sequence_tactic Tactics.keepers_merged [A244151] [A244151.P3900343812735218838.a, A244151.P10576933062632127694.a] []

end A244151

/-! ## A244151.P15633610833707071200

`∑[or(1, a(n-2))]` with `a(0)=2, a(1)=1, a(2)=1, a(3)=4`
-/

namespace A244151.P15633610833707071200
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 1, 1, 4] fun n f1 =>
  Nat.lor 1 (f1 (n - 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A244151.P15633610833707071200

namespace A244151

/-- `∑[or(1, a(n-2))]` -/
def P15633610833707071200.Spec : Prop :=
  ∀ n, (P15633610833707071200.a n : ℤ) = A244151 (n + 1)

end A244151

/-! ## A244151.P8623067634627489823

`lt[(n-3)*(n-2)%6, n]`
-/

namespace A244151.P8623067634627489823
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 3) * Int.tmod ((n : ℤ) - 2) 6

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A244151.P8623067634627489823

namespace A244151

/-- `lt[(n-3)*(n-2)%6, n]` -/
def P8623067634627489823.Spec : Prop :=
  ∀ n, (P8623067634627489823.a n : ℤ) = A244151 (n + 1)

end A244151

/-! ## A244151.P4430103995490238859

`∑[6-a(n-1)]` with `a(0)=2, a(1)=1, a(2)=1, a(3)=4, a(4)=1`
-/

namespace A244151.P4430103995490238859
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2, 1, 1, 4, 1] fun n f1 =>
  6 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A244151.P4430103995490238859

namespace A244151

/-- `∑[6-a(n-1)]` -/
def P4430103995490238859.Spec : Prop :=
  ∀ n, P4430103995490238859.a n = A244151 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P4430103995490238859.correct : P4430103995490238859.Spec := by
  sequence_tactic Tactics.keepers_merged [A244151] [A244151.P4430103995490238859.f1, A244151.P4430103995490238859.a, A244151.P10576933062632127694.a] []

end A244151

/-! ## A244151.P17066986741418694048

`comp[xor(4, n+1)-floor(xor(1, n+3)/4)]`
-/

namespace A244151.P17066986741418694048
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.xor 4 (n + 1) : ℤ) - ⌊(Nat.xor 1 (n + 3) : ℚ) / 4⌋

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A244151.P17066986741418694048

namespace A244151

/-- `comp[xor(4, n+1)-floor(xor(1, n+3)/4)]` -/
def P17066986741418694048.Spec : Prop :=
  ∀ n, (P17066986741418694048.a n : ℤ) = A244151 (n + 1)

end A244151

/-! ## A244151.P3257574383935750692

`A008574(∑[char[2*n+3]])+n+1`
-/

namespace A244151.P3257574383935750692
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 3

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008574 (∑ j ∈ Finset.range (n + 1), f1 j) + (n + 1 : ℤ)

end

end A244151.P3257574383935750692

namespace A244151

/-- `A008574(∑[char[2*n+3]])+n+1` -/
def P3257574383935750692.Spec : Prop :=
  ∀ n, P3257574383935750692.a n = A244151 (n + 1)

end A244151

/-! ## A244151.P9935652560032013590

`A113127(A065033(n))-1+n`
-/

namespace A244151.P9935652560032013590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113127 (A065033 n).toNat - 1 + (n : ℤ)

end

end A244151.P9935652560032013590

namespace A244151

/-- `A113127(A065033(n))-1+n` -/
def P9935652560032013590.Spec : Prop :=
  ∀ n, P9935652560032013590.a n = A244151 (n + 1)

end A244151

/-! ## A244151.P11453940957089514539

`A004280(2*A065033(n))+n`
-/

namespace A244151.P11453940957089514539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004280 (2 * A065033 n).toNat + (n : ℤ)

end

end A244151.P11453940957089514539

namespace A244151

/-- `A004280(2*A065033(n))+n` -/
def P11453940957089514539.Spec : Prop :=
  ∀ n, P11453940957089514539.a n = A244151 (n + 1)

end A244151

/-! ## A244151.P16042312642636447958

`eq[A329031(n+2), A329031(n)]`
-/

namespace A244151.P16042312642636447958
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329031 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329031 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A244151.P16042312642636447958

namespace A244151

/-- `eq[A329031(n+2), A329031(n)]` -/
def P16042312642636447958.Spec : Prop :=
  ∀ n, (P16042312642636447958.a n : ℤ) = A244151 (n + 1)

end A244151

/-! ## A244151.P11711741499456984268

`∪[A047243(n+1), A095671(n)]`
-/

namespace A244151.P11711741499456984268
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047243 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095671 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A244151.P11711741499456984268

namespace A244151

/-- `∪[A047243(n+1), A095671(n)]` -/
def P11711741499456984268.Spec : Prop :=
  ∀ n, (P11711741499456984268.a n : ℤ) = A244151 (n + 1)

end A244151

/-! ## A244151.P3450556996282384710

`∪[A047243(n+1), A115099(n)]`
-/

namespace A244151.P3450556996282384710
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047243 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115099 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A244151.P3450556996282384710

namespace A244151

/-- `∪[A047243(n+1), A115099(n)]` -/
def P3450556996282384710.Spec : Prop :=
  ∀ n, (P3450556996282384710.a n : ℤ) = A244151 (n + 1)

end A244151

/-! ## A244151.P8290500370763130183

`∪[A047243(n+1), A198643(n)]`
-/

namespace A244151.P8290500370763130183
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047243 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198643 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A244151.P8290500370763130183

namespace A244151

/-- `∪[A047243(n+1), A198643(n)]` -/
def P8290500370763130183.Spec : Prop :=
  ∀ n, (P8290500370763130183.a n : ℤ) = A244151 (n + 1)

end A244151

/-! ## A244151.P8401847977895986920

`eq[A010160(n), A241665(n+1)]`
-/

namespace A244151.P8401847977895986920
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010160 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241665 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A244151.P8401847977895986920

namespace A244151

/-- `eq[A010160(n), A241665(n+1)]` -/
def P8401847977895986920.Spec : Prop :=
  ∀ n, (P8401847977895986920.a n : ℤ) = A244151 (n + 1)

end A244151

/-! ## A244151.P7462715651923008086

`record[A127365(n)+2+n]`
-/

namespace A244151.P7462715651923008086
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127365 n + 2 + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A244151.P7462715651923008086

namespace A244151

/-- `record[A127365(n)+2+n]` -/
def P7462715651923008086.Spec : Prop :=
  ∀ n, P7462715651923008086.a n = A244151 (n + 1)

end A244151

/-! ## A244151.P11099291758107835527

`record[A266285(n)+A057077(n)]`
-/

namespace A244151.P11099291758107835527
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266285 n + A057077 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A244151.P11099291758107835527

namespace A244151

/-- `record[A266285(n)+A057077(n)]` -/
def P11099291758107835527.Spec : Prop :=
  ∀ n, P11099291758107835527.a n = A244151 (n + 1)

end A244151

/-! ## A244151.P9539277307438103633

`A047226(eq[0, A147699(n)])`
-/

namespace A244151.P9539277307438103633
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147699 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047226 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A244151.P9539277307438103633

namespace A244151

/-- `A047226(eq[0, A147699(n)])` -/
def P9539277307438103633.Spec : Prop :=
  ∀ n, P9539277307438103633.a n = A244151 (n + 1)

end A244151

/-! ## A244151.P12189970261502581713

`record[A222257(A222257(n+1))-1]`
-/

namespace A244151.P12189970261502581713
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222257 (A222257 (n + 1)).toNat - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A244151.P12189970261502581713

namespace A244151

/-- `record[A222257(A222257(n+1))-1]` -/
def P12189970261502581713.Spec : Prop :=
  ∀ n, P12189970261502581713.a n = A244151 (n + 1)

end A244151

/-! ## A244151.P3510209942839752305

`A011760(a(n-2)+5)` with `a(0)=2, a(1)=3, a(2)=4`
-/

namespace A244151.P3510209942839752305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 3, 4] fun n a =>
  A011760 (a (n - 2) + 5).toNat

end

end A244151.P3510209942839752305

namespace A244151

/-- `A011760(a(n-2)+5)` -/
def P3510209942839752305.Spec : Prop :=
  ∀ n, P3510209942839752305.a n = A244151 (n + 1)

end A244151

/-!
# A244153: Permutation of natural numbers, the odd bisection of A156552 halved; equally, a composition of A064216 and A156552: a(n) = A156552(A064216(n)).

The programs for A244153, the canonical program `A244153.P2527319168795236784` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A244153 has offset 1).

The definition of A244153 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A244153.P2527319168795236784

`A156552(A064216(n+1))`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A244153

/-- `A156552(A064216(n+1))` -/
def P2527319168795236784.Spec : Prop :=
  ∀ n, P2527319168795236784.a n = A244153 (n + 1)

theorem P2527319168795236784.correct : P2527319168795236784.Spec := by
  intro n
  simp only [A244153, Nat.add_sub_cancel]

end A244153

/-! ## A244153.P11746889162791063939

`A156552(2*n+1)/2`
-/

namespace A244153.P11746889162791063939
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A156552 (2 * n + 1) : ℚ) / 2

end

end A244153.P11746889162791063939

namespace A244153

/-- `A156552(2*n+1)/2` -/
def P11746889162791063939.Spec : Prop :=
  ∀ n, P11746889162791063939.a n = (A244153 (n + 1) : ℚ)

end A244153

/-! ## A244153.P5315851539326695411

`A005941(A064989(2*n+1))-1`
-/

namespace A244153.P5315851539326695411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005941 (A064989 (2 * n + 1)).toNat - 1

end

end A244153.P5315851539326695411

namespace A244153

/-- `A005941(A064989(2*n+1))-1` -/
def P5315851539326695411.Spec : Prop :=
  ∀ n, P5315851539326695411.a n = A244153 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5315851539326695411.correct : P5315851539326695411.Spec := by
  intro n
  simp only [A244153, Nat.add_sub_cancel, A244153.P5315851539326695411.a, A244153.P2527319168795236784.a, A005941, A005941.P17275936780034543328.a, A064216, A064216.P5935432423843156478.a, A064989, A064989.P2068368621474667966.f1, A064989.P2068368621474667966.a, A156552, A156552.P8999755264744801691.a, A000079, A000079.P10855139691139572931.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A008578, A008578.P3639467937083264764.a, A052126, A052126.P1944428405920482243.a, A061395, A061395.P8431317036300486107.a, A006530, A006530.P7497384957521200611.a, A029837, A029837.P1050578713049589.a, A087207, A087207.P11502774318173954539.a, A158611, A158611.P9275629407611603775.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A028234, A028234.P14857795114050463851.f1, A028234.P14857795114050463851.a, A055396, A055396.P17826085050628259744.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A244153

/-! ## A244153.P5338400985403799492

`A324104(2*n+1)-A324103(2*n+1)/2`
-/

namespace A244153.P5338400985403799492
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A324104 (2 * n + 1) : ℚ) - (A324103 (2 * n + 1) : ℚ) / 2

end

end A244153.P5338400985403799492

namespace A244153

/-- `A324104(2*n+1)-A324103(2*n+1)/2` -/
def P5338400985403799492.Spec : Prop :=
  ∀ n, P5338400985403799492.a n = (A244153 (n + 1) : ℚ)

end A244153

/-! ## A244153.P15717871452587264886

`floor(A005941(2*n+1)/2)`
-/

namespace A244153.P15717871452587264886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A005941 (2 * n + 1) : ℚ) / 2⌋

end

end A244153.P15717871452587264886

namespace A244153

/-- `floor(A005941(2*n+1)/2)` -/
def P15717871452587264886.Spec : Prop :=
  ∀ n, P15717871452587264886.a n = A244153 (n + 1)

end A244153

/-! ## A244153.P11579938197881804448

`(A323905(2*n+1)+A048675(2*n+1))/2`
-/

namespace A244153.P11579938197881804448
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A323905 (2 * n + 1) + A048675 (2 * n + 1) : ℚ) / 2

end

end A244153.P11579938197881804448

namespace A244153

/-- `(A323905(2*n+1)+A048675(2*n+1))/2` -/
def P11579938197881804448.Spec : Prop :=
  ∀ n, P11579938197881804448.a n = (A244153 (n + 1) : ℚ)

end A244153

/-! ## A244153.P2502605362327459744

`(A297168(2*n+1)+A297112(2*n+1))/2`
-/

namespace A244153.P2502605362327459744
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A297168 (2 * n + 1) + A297112 (2 * n + 1) : ℚ) / 2

end

end A244153.P2502605362327459744

namespace A244153

/-- `(A297168(2*n+1)+A297112(2*n+1))/2` -/
def P2502605362327459744.Spec : Prop :=
  ∀ n, P2502605362327459744.a n = (A244153 (n + 1) : ℚ)

end A244153

/-! ## A244153.P7496071471425543995

`(A324865(2*n+1)+A323244(2*n+1))/2`
-/

namespace A244153.P7496071471425543995
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A324865 (2 * n + 1) + A323244 (2 * n + 1) : ℚ) / 2

end

end A244153.P7496071471425543995

namespace A244153

/-- `(A324865(2*n+1)+A323244(2*n+1))/2` -/
def P7496071471425543995.Spec : Prop :=
  ∀ n, P7496071471425543995.a n = (A244153 (n + 1) : ℚ)

end A244153

/-! ## A244153.P3917005749646447290

`(A323243(2*n+1)-A324865(2*n+1))/2`
-/

namespace A244153.P3917005749646447290
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A323243 (2 * n + 1) - A324865 (2 * n + 1) : ℚ) / 2

end

end A244153.P3917005749646447290

namespace A244153

/-- `(A323243(2*n+1)-A324865(2*n+1))/2` -/
def P3917005749646447290.Spec : Prop :=
  ∀ n, P3917005749646447290.a n = (A244153 (n + 1) : ℚ)

end A244153

/-! ## A244153.P10305654917670258795

`xor(A324865(2*n+1), A324867(2*n+1))/2`
-/

namespace A244153.P10305654917670258795
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.xor (A324865 (2 * n + 1)) (A324867 (2 * n + 1)) : ℚ) / 2

end

end A244153.P10305654917670258795

namespace A244153

/-- `xor(A324865(2*n+1), A324867(2*n+1))/2` -/
def P10305654917670258795.Spec : Prop :=
  ∀ n, P10305654917670258795.a n = (A244153 (n + 1) : ℚ)

end A244153

/-! ## A244153.P11387765523823738024

`A332816(A332819(A108548(2*n+1)))`
-/

namespace A244153.P11387765523823738024
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332816 (A332819 (A108548 (2 * n + 1)).toNat).toNat

end

end A244153.P11387765523823738024

namespace A244153

/-- `A332816(A332819(A108548(2*n+1)))` -/
def P11387765523823738024.Spec : Prop :=
  ∀ n, P11387765523823738024.a n = A244153 (n + 1)

end A244153

/-! ## A244153.P4345458177457784183

`(A292382(2*n+1)+A292380(2*n+1))/2`
-/

namespace A244153.P4345458177457784183
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A292382 (2 * n + 1) + A292380 (2 * n + 1) : ℚ) / 2

end

end A244153.P4345458177457784183

namespace A244153

/-- `(A292382(2*n+1)+A292380(2*n+1))/2` -/
def P4345458177457784183.Spec : Prop :=
  ∀ n, P4345458177457784183.a n = (A244153 (n + 1) : ℚ)

end A244153

/-! ## A244153.P9913236153509373368

`A305418(A091202(2*n+1))/2`
-/

namespace A244153.P9913236153509373368
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A305418 (A091202 (2 * n + 1)).toNat : ℚ) / 2

end

end A244153.P9913236153509373368

namespace A244153

/-- `A305418(A091202(2*n+1))/2` -/
def P9913236153509373368.Spec : Prop :=
  ∀ n, P9913236153509373368.a n = (A244153 (n + 1) : ℚ)

end A244153

/-! ## A244153.P15068618606147319049

`A332816(A108548(2*n+1))/2`
-/

namespace A244153.P15068618606147319049
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A332816 (A108548 (2 * n + 1)).toNat : ℚ) / 2

end

end A244153.P15068618606147319049

namespace A244153

/-- `A332816(A108548(2*n+1))/2` -/
def P15068618606147319049.Spec : Prop :=
  ∀ n, P15068618606147319049.a n = (A244153 (n + 1) : ℚ)

end A244153

/-! ## A244153.P10312955287776299901

`A052331(A302023(A064989(2*n+1)))`
-/

namespace A244153.P10312955287776299901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052331 (A302023 (A064989 (2 * n + 1)).toNat).toNat

end

end A244153.P10312955287776299901

namespace A244153

/-- `A052331(A302023(A064989(2*n+1)))` -/
def P10312955287776299901.Spec : Prop :=
  ∀ n, P10312955287776299901.a n = A244153 (n + 1)

end A244153

/-! ## A244153.P14683629843030712768

`A269388(A302025(2*n+1))/2`
-/

namespace A244153.P14683629843030712768
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A269388 (A302025 (2 * n + 1)).toNat : ℚ) / 2

end

end A244153.P14683629843030712768

namespace A244153

/-- `A269388(A302025(2*n+1))/2` -/
def P14683629843030712768.Spec : Prop :=
  ∀ n, P14683629843030712768.a n = (A244153 (n + 1) : ℚ)

end A244153

/-! ## A244153.P3209979645803919081

`A052331(A302023(2*n+1))/2`
-/

namespace A244153.P3209979645803919081
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A052331 (A302023 (2 * n + 1)).toNat : ℚ) / 2

end

end A244153.P3209979645803919081

namespace A244153

/-- `A052331(A302023(2*n+1))/2` -/
def P3209979645803919081.Spec : Prop :=
  ∀ n, P3209979645803919081.a n = (A244153 (n + 1) : ℚ)

end A244153

/-! ## A244153.P3802809269079162004

`A048675(A332462(2*n+1))/2`
-/

namespace A244153.P3802809269079162004
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A048675 (A332462 (2 * n + 1)).toNat : ℚ) / 2

end

end A244153.P3802809269079162004

namespace A244153

/-- `A048675(A332462(2*n+1))/2` -/
def P3802809269079162004.Spec : Prop :=
  ∀ n, P3802809269079162004.a n = (A244153 (n + 1) : ℚ)

end A244153

/-!
# A244154: Permutation of natural numbers: a(0) = 1, a(1) = 2, a(2n) = A254049(a(n)), a(2n+1) = 3*a(n)-1; composition of A048673 and A005940.

The programs for A244154, the canonical program `A244154.P13695817551395832827` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A244154 has offset 0).

The definition of A244154 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A244154.P13695817551395832827

`A048673(A005940(n+1))`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A244154

/-- `A048673(A005940(n+1))` -/
def P13695817551395832827.Spec : Prop :=
  ∀ n, P13695817551395832827.a n = A244154 n

theorem P13695817551395832827.correct : P13695817551395832827.Spec := by
  intro n
  simp only [A244154]

end A244154

/-! ## A244154.P14283502925722546999

`round(A005940(Δ[n²])/2)`
-/

namespace A244154.P14283502925722546999
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A005940 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat : ℚ) / 2)

end

end A244154.P14283502925722546999

namespace A244154

/-- `round(A005940(Δ[n²])/2)` -/
def P14283502925722546999.Spec : Prop :=
  ∀ n, P14283502925722546999.a n = A244154 n

end A244154

/-! ## A244154.P2065632726551934079

`ceil(A005940(1+2*n)/2)`
-/

namespace A244154.P2065632726551934079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A005940 (1 + 2 * n) : ℚ) / 2⌉

end

end A244154.P2065632726551934079

namespace A244154

/-- `ceil(A005940(1+2*n)/2)` -/
def P2065632726551934079.Spec : Prop :=
  ∀ n, P2065632726551934079.a n = A244154 n

end A244154

/-! ## A244154.P2383121206404625994

`(A005940(2*n+1)+1)/2`
-/

namespace A244154.P2383121206404625994
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005940 (2 * n + 1) + 1 : ℚ) / 2

end

end A244154.P2383121206404625994

namespace A244154

/-- `(A005940(2*n+1)+1)/2` -/
def P2383121206404625994.Spec : Prop :=
  ∀ n, P2383121206404625994.a n = (A244154 n : ℚ)

end A244154

/-! ## A244154.P16658189090424045191

`A292602(4*n+1)+1`
-/

namespace A244154.P16658189090424045191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292602 (4 * n + 1) + 1

end

end A244154.P16658189090424045191

namespace A244154

/-- `A292602(4*n+1)+1` -/
def P16658189090424045191.Spec : Prop :=
  ∀ n, P16658189090424045191.a n = A244154 n

end A244154

/-! ## A244154.P10559115774119682602

`A014682(A005940(2*n+1)+1)`
-/

namespace A244154.P10559115774119682602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A005940 (2 * n + 1) + 1).toNat

end

end A244154.P10559115774119682602

namespace A244154

/-- `A014682(A005940(2*n+1)+1)` -/
def P10559115774119682602.Spec : Prop :=
  ∀ n, P10559115774119682602.a n = A244154 n

end A244154

/-! ## A244154.P4749747645561722634

`A302042(A005940(2*n+1)+1)`
-/

namespace A244154.P4749747645561722634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302042 (A005940 (2 * n + 1) + 1).toNat

end

end A244154.P4749747645561722634

namespace A244154

/-- `A302042(A005940(2*n+1)+1)` -/
def P4749747645561722634.Spec : Prop :=
  ∀ n, P4749747645561722634.a n = A244154 n

end A244154

/-! ## A244154.P15951660901522903567

`A318516(A005940(2*n+1)+1)`
-/

namespace A244154.P15951660901522903567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318516 (A005940 (2 * n + 1) + 1).toNat

end

end A244154.P15951660901522903567

namespace A244154

/-- `A318516(A005940(2*n+1)+1)` -/
def P15951660901522903567.Spec : Prop :=
  ∀ n, P15951660901522903567.a n = A244154 n

end A244154

/-! ## A244154.P4602957627291815533

`A332893(A005940(2*n+1)+1)`
-/

namespace A244154.P4602957627291815533
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332893 (A005940 (2 * n + 1) + 1).toNat

end

end A244154.P4602957627291815533

namespace A244154

/-- `A332893(A005940(2*n+1)+1)` -/
def P4602957627291815533.Spec : Prop :=
  ∀ n, P4602957627291815533.a n = A244154 n

end A244154

/-! ## A244154.P11081580817418977525

`A003602(A005940(2*n+1))`
-/

namespace A244154.P11081580817418977525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003602 (A005940 (2 * n + 1)).toNat

end

end A244154.P11081580817418977525

namespace A244154

/-- `A003602(A005940(2*n+1))` -/
def P11081580817418977525.Spec : Prop :=
  ∀ n, P11081580817418977525.a n = A244154 n

end A244154

/-! ## A244154.P17149648545733694669

`A008619(A005940(n+1+n))`
-/

namespace A244154.P17149648545733694669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A005940 (n + 1 + n)).toNat

end

end A244154.P17149648545733694669

namespace A244154

/-- `A008619(A005940(n+1+n))` -/
def P17149648545733694669.Spec : Prop :=
  ∀ n, P17149648545733694669.a n = A244154 n

end A244154

/-! ## A244154.P15572372272111947318

`A025480(A005940(2*n+1)+1)`
-/

namespace A244154.P15572372272111947318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025480 (A005940 (2 * n + 1) + 1).toNat

end

end A244154.P15572372272111947318

namespace A244154

/-- `A025480(A005940(2*n+1)+1)` -/
def P15572372272111947318.Spec : Prop :=
  ∀ n, P15572372272111947318.a n = A244154 n

end A244154

/-! ## A244154.P10650533606005042607

`A026741(A005940(2*n+1)+1)`
-/

namespace A244154.P10650533606005042607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 (A005940 (2 * n + 1) + 1).toNat

end

end A244154.P10650533606005042607

namespace A244154

/-- `A026741(A005940(2*n+1)+1)` -/
def P10650533606005042607.Spec : Prop :=
  ∀ n, P10650533606005042607.a n = A244154 n

end A244154

/-! ## A244154.P1563076995031750261

`A032742(A005940(2*n+1)+1)`
-/

namespace A244154.P1563076995031750261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032742 (A005940 (2 * n + 1) + 1).toNat

end

end A244154.P1563076995031750261

namespace A244154

/-- `A032742(A005940(2*n+1)+1)` -/
def P1563076995031750261.Spec : Prop :=
  ∀ n, P1563076995031750261.a n = A244154 n

end A244154

/-! ## A244154.P9327971594953504154

`A246277(A005940(2*n+1)+1)`
-/

namespace A244154.P9327971594953504154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246277 (A005940 (2 * n + 1) + 1).toNat

end

end A244154.P9327971594953504154

namespace A244154

/-- `A246277(A005940(2*n+1)+1)` -/
def P9327971594953504154.Spec : Prop :=
  ∀ n, P9327971594953504154.a n = A244154 n

end A244154

/-! ## A244154.P7357446003152867168

`A252463(A005940(2*n+1)+1)`
-/

namespace A244154.P7357446003152867168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252463 (A005940 (2 * n + 1) + 1).toNat

end

end A244154.P7357446003152867168

namespace A244154

/-- `A252463(A005940(2*n+1)+1)` -/
def P7357446003152867168.Spec : Prop :=
  ∀ n, P7357446003152867168.a n = A244154 n

end A244154

/-! ## A244154.P3019957506480919012

`A253554(A005940(2*n+1)+1)`
-/

namespace A244154.P3019957506480919012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253554 (A005940 (2 * n + 1) + 1).toNat

end

end A244154.P3019957506480919012

namespace A244154

/-- `A253554(A005940(2*n+1)+1)` -/
def P3019957506480919012.Spec : Prop :=
  ∀ n, P3019957506480919012.a n = A244154 n

end A244154

/-! ## A244154.P17326024503090592899

`A332897(A108546(A332808(A332815(2*n))))`
-/

namespace A244154.P17326024503090592899
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332897 (A108546 (A332808 (A332815 (2 * n)).toNat).toNat).toNat

end

end A244154.P17326024503090592899

namespace A244154

/-- `A332897(A108546(A332808(A332815(2*n))))` -/
def P17326024503090592899.Spec : Prop :=
  ∀ n, P17326024503090592899.a n = A244154 n

end A244154

/-! ## A244154.P12259307080676323976

`A246552(2*A005940(2*n+1))`
-/

namespace A244154.P12259307080676323976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246552 (2 * A005940 (2 * n + 1)).toNat

end

end A244154.P12259307080676323976

namespace A244154

/-- `A246552(2*A005940(2*n+1))` -/
def P12259307080676323976.Spec : Prop :=
  ∀ n, P12259307080676323976.a n = A244154 n

end A244154

/-! ## A244154.P10821100375336281970

`A285712(A245612(A054429(2*n+1)))`
-/

namespace A244154.P10821100375336281970
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285712 (A245612 (A054429 (2 * n + 1)).toNat).toNat

end

end A244154.P10821100375336281970

namespace A244154

/-- `A285712(A245612(A054429(2*n+1)))` -/
def P10821100375336281970.Spec : Prop :=
  ∀ n, P10821100375336281970.a n = A244154 n

end A244154

/-!
# A244155: Numbers n such that when the n-th Catalan restricted growth string [b_k, b_{k-1}, ..., b_2, b_1] (see A239903) is viewed as a simple numeral in Catalan Base: b_k*C(k) + b_{k-1}*C(k-1) + ... + b_2*C(2) + b_1*C(1) it is equal to n. Here C(m) = A000108(m).

The programs for A244155, there is no canonical definition to state claims against.
-/

/-! ## A244155.P8511853687993332540

`record[A197433(floor((n+4)/6))+n%2]`
-/

namespace A244155.P8511853687993332540
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A197433 ⌊(n + 4 : ℚ) / 6⌋.toNat + ((n % 2 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A244155.P8511853687993332540

/-! ## A244155.P9229659306292254178

`∪[A197433(n)+1, A197433(n)]`
-/

namespace A244155.P9229659306292254178
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A197433 n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A197433 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A244155.P9229659306292254178

/-! ## A244155.P11210397949668950253

`eq[0, A244157(n)]`
-/

namespace A244155.P11210397949668950253
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244157 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A244155.P11210397949668950253

/-! ## A244155.P14785408483089646537

`comp[A244156(n+1)]`
-/

namespace A244155.P14785408483089646537
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244156 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A244155.P14785408483089646537

/-! ## A244155.P1054528505627039933

`lt[A244157(A008611(3*n+1)), 1]`
-/

namespace A244155.P1054528505627039933
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244157 (A008611 (3 * n + 1)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A244155.P1054528505627039933

/-! ## A244155.P6468709360946355693

`lt[A244157(n), A040001(A095841(n+1))]`
-/

namespace A244155.P6468709360946355693
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244157 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040001 (A095841 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A244155.P6468709360946355693

/-!
# A244156: Numbers n such that when the n-th Catalan restricted growth string [b_k, b_{k-1}, ..., b_2, b_1] (see A239903) is viewed as a simple numeral in Catalan Base: b_k*C(k) + b_{k-1}*C(k-1) + ... + b_2*C(2) +b_1*C(1) it differs from n. Here C(m) = A000108(m).

The programs for A244156, there is no canonical definition to state claims against.
-/

/-! ## A244156.P7417566160054564122

`comp[A244155(n)]`
-/

namespace A244156.P7417566160054564122
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244155 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A244156.P7417566160054564122

/-! ## A244156.P3411694599660058464

`lt[0, A244157(n)]`
-/

namespace A244156.P3411694599660058464
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244157 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A244156.P3411694599660058464

/-! ## A244156.P13141684712952470957

`eq[1, A158388(2*A244157(n))]`
-/

namespace A244156.P13141684712952470957
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158388 (2 * A244157 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A244156.P13141684712952470957

/-! ## A244156.P4704043449978530325

`lt[1, A244231(1-A244231(n)+n)]`
-/

namespace A244156.P4704043449978530325
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244231 (1 - A244231 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A244156.P4704043449978530325

/-! ## A244156.P6177255979736432752

`eq[1, gcd(A244157(n), A256048(n))]`
-/

namespace A244156.P6177255979736432752
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A244157 n) (A256048 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A244156.P6177255979736432752

/-! ## A244156.P14469756208721865982

`eq[A057427(n), A158388(A244157(n))]`
-/

namespace A244156.P14469756208721865982
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158388 (A244157 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A244156.P14469756208721865982

/-! ## A244156.P14204979169266779605

`eq[1, A158388(A244157(n)/A158388(n))]`
-/

namespace A244156.P14204979169266779605
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158388 (SequenceMachineLib.roundAway ((A244157 n : ℚ) / (A158388 n : ℚ))).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A244156.P14204979169266779605

/-! ## A244156.P7506322456661550781

`eq[1, A158388(A244157(n)²)]`
-/

namespace A244156.P7506322456661550781
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158388 (A244157 n ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A244156.P7506322456661550781

/-!
# A244157: a(n) = difference between n and the n-th Catalan restricted growth string [b_k, b_{k-1}, ..., b_2, b_1] (see A239903) when it is viewed as a simple numeral in Catalan Base: b_k*C(k) + b_{k-1}*C(k-1) + ... + b_2*C(2) +b_1*C(1). Here C(m) = A000108(m).

The programs for A244157, there is no canonical definition to state claims against.
-/

/-! ## A244157.P2701550119503929992

`A257684(A057357(n))^A144374(3*n+2)`
-/

namespace A244157.P2701550119503929992
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A257684 (A057357 n).toNat : ℚ) ^ (A144374 (3 * n + 2) : ℤ)

end

end A244157.P2701550119503929992

/-!
# A244158: If n = Sum c_i * 10^i then a(n) = Sum c_i * Cat(i+1), where Cat(k) = A000108(k).

The programs for A244158, the canonical program `A244158.P16181830196420561079` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A244158 has offset 0).

The definition of A244158 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 101 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A244158.P3107547598793340853

`A028897(n)+char[A232657(n+1)]`
-/

namespace A244158.P3107547598793340853
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232657 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028897 n + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A244158.P3107547598793340853

namespace A244158

/-- `A028897(n)+char[A232657(n+1)]` -/
def P3107547598793340853.Spec : Prop :=
  ∀ n, P3107547598793340853.a n = A244158 n

end A244158

/-! ## A244158.P7111652365828284119

`A028897(n)+char[A115005(3*n+5)]`
-/

namespace A244158.P7111652365828284119
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115005 (3 * n + 5)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028897 n + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A244158.P7111652365828284119

namespace A244158

/-- `A028897(n)+char[A115005(3*n+5)]` -/
def P7111652365828284119.Spec : Prop :=
  ∀ n, P7111652365828284119.a n = A244158 n

end A244158

/-! ## A244158.P13079302736329772610

`(n-8*floor(n/10))%A003410(A322001(n))`
-/

namespace A244158.P13079302736329772610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((n : ℤ) - 8 * ⌊(n : ℚ) / 10⌋) (A003410 (A322001 n).toNat)

end

end A244158.P13079302736329772610

namespace A244158

/-- `(n-8*floor(n/10))%A003410(A322001(n))` -/
def P13079302736329772610.Spec : Prop :=
  ∀ n, P13079302736329772610.a n = A244158 n

end A244158

/-! ## A244158.P15412889752094997823

`A004526(A028898(n)+A007953(n))`
-/

namespace A244158.P15412889752094997823
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A028898 n + A007953 n).toNat

end

end A244158.P15412889752094997823

namespace A244158

/-- `A004526(A028898(n)+A007953(n))` -/
def P15412889752094997823.Spec : Prop :=
  ∀ n, P15412889752094997823.a n = A244158 n

end A244158

/-! ## A244158.P16181830196420561079

`A028897(n)+A027870(A000196(n))`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A244158

/-- `A028897(n)+A027870(A000196(n))` -/
def P16181830196420561079.Spec : Prop :=
  ∀ n, P16181830196420561079.a n = A244158 n

theorem P16181830196420561079.correct : P16181830196420561079.Spec := by
  intro n
  simp only [A244158]

end A244158

/-! ## A244158.P7942262667683086155

`A054899(A054899(n))+A028897(n)`
-/

namespace A244158.P7942262667683086155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054899 (A054899 n).toNat + A028897 n

end

end A244158.P7942262667683086155

namespace A244158

/-- `A054899(A054899(n))+A028897(n)` -/
def P7942262667683086155.Spec : Prop :=
  ∀ n, P7942262667683086155.a n = A244158 n

end A244158

/-! ## A244158.P1050344422293268071

`A185264(A027868(n))+A028897(n)`
-/

namespace A244158.P1050344422293268071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185264 (A027868 n).toNat + A028897 n

end

end A244158.P1050344422293268071

namespace A244158

/-- `A185264(A027868(n))+A028897(n)` -/
def P1050344422293268071.Spec : Prop :=
  ∀ n, P1050344422293268071.a n = A244158 n

end A244158

/-! ## A244158.P3386909674902007443

`A322001(n)-A054899(A054899(n))`
-/

namespace A244158.P3386909674902007443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322001 n - A054899 (A054899 n).toNat

end

end A244158.P3386909674902007443

namespace A244158

/-- `A322001(n)-A054899(A054899(n))` -/
def P3386909674902007443.Spec : Prop :=
  ∀ n, P3386909674902007443.a n = A244158 n

end A244158

/-! ## A244158.P5801460977125464810

`A322001(n)-A059995(A059995(n))`
-/

namespace A244158.P5801460977125464810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322001 n - A059995 (A059995 n).toNat

end

end A244158.P5801460977125464810

namespace A244158

/-- `A322001(n)-A059995(A059995(n))` -/
def P5801460977125464810.Spec : Prop :=
  ∀ n, P5801460977125464810.a n = A244158 n

/-- Found by the tactic `unfold_references`. -/
theorem P5801460977125464810.correct : P5801460977125464810.Spec := by
  intro n
  simp only [A244158, Nat.add_sub_cancel, A244158.P5801460977125464810.a, A244158.P16181830196420561079.a, A000196, A000196.P15434771586934192083.a, A027870, A027870.P15841948171125213496.f1, A027870.P15841948171125213496.a, A028897, A028897.P7904796263948260869.a, A059995, A059995.P135539884652528526.a, A322001, A322001.P3183650715240148903.a, A000007, A000007.P6599383543502402472.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A244158

/-! ## A244158.P10206103205370471479

`or(A028897(n), A071839(A071860(n+1)))`
-/

namespace A244158.P10206103205370471479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A028897 n) (A071839 (A071860 (n + 1)).toNat)

end

end A244158.P10206103205370471479

namespace A244158

/-- `or(A028897(n), A071839(A071860(n+1)))` -/
def P10206103205370471479.Spec : Prop :=
  ∀ n, P10206103205370471479.a n = A244158 n

end A244158

/-!
# A244159: Semigreedy Catalan Representation of nonnegative integers.

The programs for A244159, there is no canonical definition to state claims against.
-/

/-! ## A244159.P12951118281763415774

`A239903(record[A014420(n²)])`
-/

namespace A244159.P12951118281763415774
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014420 (n ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239903 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A244159.P12951118281763415774

/-! ## A244159.P1138644879740260741

`A239903(n)+A332579(n)^A000165(n)`
-/

namespace A244159.P1138644879740260741
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A239903 n : ℚ) + (A332579 n : ℚ) ^ (A000165 n : ℤ)

end

end A244159.P1138644879740260741

/-! ## A244159.P13617335698313705432

`A239903(n)+A332579(n)^A008000(n)`
-/

namespace A244159.P13617335698313705432
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A239903 n : ℚ) + (A332579 n : ℚ) ^ (A008000 n : ℤ)

end

end A244159.P13617335698313705432

/-! ## A244159.P7117042040288096469

`A239903(n)+A332579(n)^A076449(n)`
-/

namespace A244159.P7117042040288096469
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A239903 n : ℚ) + (A332579 n : ℚ) ^ (A076449 n : ℤ)

end

end A244159.P7117042040288096469

/-! ## A244159.P5246137714868578702

`A239903(n)+A332579(n)^A084950(n)`
-/

namespace A244159.P5246137714868578702
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A239903 n : ℚ) + (A332579 n : ℚ) ^ (A084950 n : ℤ)

end

end A244159.P5246137714868578702

/-!
# A244160: a(0)=0, and for n >= 1, a(n) = the largest k such that k-th Catalan number <= n.

The programs for A244160, the canonical program `A244160.P12813125502844365443` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A244160 has offset 0).

The definition of A244160 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A244160.P10647918635794867233

`fp[C(2*(n+1), n)/(n+1)]`
-/

namespace A244160.P10647918635794867233
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (2 * (n + 1)) n : ℚ) / (n + 1 : ℚ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f1 j) 0

end

end A244160.P10647918635794867233

namespace A244160

/-- `fp[C(2*(n+1), n)/(n+1)]` -/
def P10647918635794867233.Spec : Prop :=
  ∀ n, (P10647918635794867233.a n : ℤ) = A244160 n

end A244160

/-! ## A244160.P16724652238349685634

`∑[char[floor(C(n+n, n)/(n+1))]]`
-/

namespace A244160.P16724652238349685634
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Nat.choose (n + n) n : ℚ) / (n + 1 : ℚ)⌋

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A244160.P16724652238349685634

namespace A244160

/-- `∑[char[floor(C(n+n, n)/(n+1))]]` -/
def P16724652238349685634.Spec : Prop :=
  ∀ n, (P16724652238349685634.a n : ℤ) = A244160 n

end A244160

/-! ## A244160.P12813125502844365443

`∑[A010058(n)]`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A244160

/-- `∑[A010058(n)]` -/
def P12813125502844365443.Spec : Prop :=
  ∀ n, P12813125502844365443.a n = A244160 n

theorem P12813125502844365443.correct : P12813125502844365443.Spec := by
  intro n
  simp only [A244160]

end A244160

/-! ## A244160.P13904179582122128799

`∑[char[A000108(n)]]`
-/

namespace A244160.P13904179582122128799
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000108 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A244160.P13904179582122128799

namespace A244160

/-- `∑[char[A000108(n)]]` -/
def P13904179582122128799.Spec : Prop :=
  ∀ n, (P13904179582122128799.a n : ℤ) = A244160 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13904179582122128799.correct : P13904179582122128799.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A244160] [A244160.P13904179582122128799.f2, A244160.P13904179582122128799.f1, A244160.P13904179582122128799.a, A244160.P12813125502844365443.f1, A244160.P12813125502844365443.a] [A000108, A000108.P17551949696095299361.a, A010058, A010058.P9795488456409401604.f1, A010058.P9795488456409401604.a]

end A244160

/-! ## A244160.P5165153315504884331

`∑[char[A099363(n)]]`
-/

namespace A244160.P5165153315504884331
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099363 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A244160.P5165153315504884331

namespace A244160

/-- `∑[char[A099363(n)]]` -/
def P5165153315504884331.Spec : Prop :=
  ∀ n, (P5165153315504884331.a n : ℤ) = A244160 n

end A244160

/-! ## A244160.P15547384919587744243

`∑[char[A099364(n)]]`
-/

namespace A244160.P15547384919587744243
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099364 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A244160.P15547384919587744243

namespace A244160

/-- `∑[char[A099364(n)]]` -/
def P15547384919587744243.Spec : Prop :=
  ∀ n, (P15547384919587744243.a n : ℤ) = A244160 n

end A244160

/-! ## A244160.P4629417921608315368

`∑[char[A120588(n)]]`
-/

namespace A244160.P4629417921608315368
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120588 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A244160.P4629417921608315368

namespace A244160

/-- `∑[char[A120588(n)]]` -/
def P4629417921608315368.Spec : Prop :=
  ∀ n, (P4629417921608315368.a n : ℤ) = A244160 n

end A244160

/-! ## A244160.P9611535461848685645

`∑[char[A208355(n)]]`
-/

namespace A244160.P9611535461848685645
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208355 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A244160.P9611535461848685645

namespace A244160

/-- `∑[char[A208355(n)]]` -/
def P9611535461848685645.Spec : Prop :=
  ∀ n, (P9611535461848685645.a n : ℤ) = A244160 n

end A244160

/-! ## A244160.P6734299017132091690

`∑[char[A211216(n)]]`
-/

namespace A244160.P6734299017132091690
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211216 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A244160.P6734299017132091690

namespace A244160

/-- `∑[char[A211216(n)]]` -/
def P6734299017132091690.Spec : Prop :=
  ∀ n, (P6734299017132091690.a n : ℤ) = A244160 n

end A244160

/-! ## A244160.P12724952862762265840

`fp[A000108(n+1)]`
-/

namespace A244160.P12724952862762265840
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000108 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A244160.P12724952862762265840

namespace A244160

/-- `fp[A000108(n+1)]` -/
def P12724952862762265840.Spec : Prop :=
  ∀ n, (P12724952862762265840.a n : ℤ) = A244160 n

end A244160

/-! ## A244160.P6971225651410213398

`∑[char[A039599(∑[n])]]`
-/

namespace A244160.P6971225651410213398
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039599 (∑ j ∈ Finset.range (n + 1), f3 j)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A244160.P6971225651410213398

namespace A244160

/-- `∑[char[A039599(∑[n])]]` -/
def P6971225651410213398.Spec : Prop :=
  ∀ n, (P6971225651410213398.a n : ℤ) = A244160 n

end A244160

/-! ## A244160.P2585257815094003188

`∑[char[A104978(∑[n])]]`
-/

namespace A244160.P2585257815094003188
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104978 (∑ j ∈ Finset.range (n + 1), f3 j)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A244160.P2585257815094003188

namespace A244160

/-- `∑[char[A104978(∑[n])]]` -/
def P2585257815094003188.Spec : Prop :=
  ∀ n, (P2585257815094003188.a n : ℤ) = A244160 n

end A244160

/-! ## A244160.P18206314745933718129

`∑[char[A120986(∑[n])]]`
-/

namespace A244160.P18206314745933718129
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120986 (∑ j ∈ Finset.range (n + 1), f3 j)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A244160.P18206314745933718129

namespace A244160

/-- `∑[char[A120986(∑[n])]]` -/
def P18206314745933718129.Spec : Prop :=
  ∀ n, (P18206314745933718129.a n : ℤ) = A244160 n

end A244160

/-! ## A244160.P4119507363679243921

`∑[char[Δ[A210628(n)]]]`
-/

namespace A244160.P4119507363679243921
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210628 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A244160.P4119507363679243921

namespace A244160

/-- `∑[char[Δ[A210628(n)]]]` -/
def P4119507363679243921.Spec : Prop :=
  ∀ n, (P4119507363679243921.a n : ℤ) = A244160 n

end A244160

/-! ## A244160.P8996637323816201367

`∑[char[A162470(n+1)]]`
-/

namespace A244160.P8996637323816201367
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162470 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A244160.P8996637323816201367

namespace A244160

/-- `∑[char[A162470(n+1)]]` -/
def P8996637323816201367.Spec : Prop :=
  ∀ n, (P8996637323816201367.a n : ℤ) = A244160 n

end A244160

/-!
# A244161: Greedy Catalan Base (A014418) interpreted as base-4 numbers, then shown in decimal.

The programs for A244161, the canonical program `A244161.P13998678586879794211` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A244161 has offset 0).

The definition of A244161 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A244160, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A244161.P13998678586879794211

`4^(A244160(n)-1)+a(n-A000108(A244160(n)))` with `a(0)=0`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A244161

/-- `4^(A244160(n)-1)+a(n-A000108(A244160(n)))` -/
def P13998678586879794211.Spec : Prop :=
  ∀ n, P13998678586879794211.a n = (A244161 n : ℚ)

end A244161

/-! ## A244161.P12493275579395986457

`A028899(A014418(n))`
-/

namespace A244161.P12493275579395986457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028899 (A014418 n).toNat

end

end A244161.P12493275579395986457

namespace A244161

/-- `A028899(A014418(n))` -/
def P12493275579395986457.Spec : Prop :=
  ∀ n, P12493275579395986457.a n = A244161 n

end A244161

/-!
# A244163: Primes which are the concatenation of three consecutive primes p, q, r while the sum (p + q + r) yields another prime.

The programs for A244163, there is no canonical definition to state claims against.
-/

/-! ## A244163.P7128631369354534166

`A030469(∑[A309864(2*n)])`
-/

namespace A244163.P7128631369354534166
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309864 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030469 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A244163.P7128631369354534166

/-!
# A244164: Number of compositions of n in which the minimal multiplicity of parts equals 1.

The programs for A244164, there is no canonical definition to state claims against.
-/

/-! ## A244164.P7526746516374406405

`2^n-A240085(n+1)`
-/

namespace A244164.P7526746516374406405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - A240085 (n + 1)

end

end A244164.P7526746516374406405

/-! ## A244164.P11463864908220252423

`A003242(n+1)+A261983(n+1)-A240085(n+1)`
-/

namespace A244164.P11463864908220252423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003242 (n + 1) + (A261983 (n + 1) - A240085 (n + 1))

end

end A244164.P11463864908220252423

/-! ## A244164.P10160072523460425325

`A242451(1+∑[1+n])`
-/

namespace A244164.P10160072523460425325
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242451 (1 + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A244164.P10160072523460425325

/-! ## A244164.P11859343208582242700

`A242451(A134869(n+1))+A000007(n)`
-/

namespace A244164.P11859343208582242700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242451 (A134869 (n + 1)).toNat + A000007 n

end

end A244164.P11859343208582242700

/-!
# A244165: Number of compositions of n in which the minimal multiplicity of parts equals 2.

The programs for A244165, there is no canonical definition to state claims against.
-/

/-! ## A244165.P514215940974762005

`A242451(∑[n+2]+3)`
-/

namespace A244165.P514215940974762005
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242451 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A244165.P514215940974762005

/-!
# A244166: Number of compositions of n in which the minimal multiplicity of parts equals 3.

The programs for A244166, there is no canonical definition to state claims against.
-/

/-! ## A244166.P1972014452449183504

`A242451(∑[n+3]+6)`
-/

namespace A244166.P1972014452449183504
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242451 (∑ j ∈ Finset.range (n + 1), f1 j + 6)

end

end A244166.P1972014452449183504

/-!
# A244167: Number of compositions of n in which the minimal multiplicity of parts equals 4.

The programs for A244167, there is no canonical definition to state claims against.
-/

/-! ## A244167.P8309066999538662135

`A242451(eq[3, A141169(n)])`
-/

namespace A244167.P8309066999538662135
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141169 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242451 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A244167.P8309066999538662135

/-! ## A244167.P1398399216103360286

`A303810(A133448(n))`
-/

namespace A244167.P1398399216103360286
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303810 (A133448 n).toNat

end

end A244167.P1398399216103360286

/-! ## A244167.P14072017578970684729

`A172099(A173781(n+1))`
-/

namespace A244167.P14072017578970684729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172099 (A173781 (n + 1)).toNat

end

end A244167.P14072017578970684729

/-!
# A244168: Number of compositions of n in which the minimal multiplicity of parts equals 5.

The programs for A244168, there is no canonical definition to state claims against.
-/

/-! ## A244168.P14952279839273134100

`A242451(A167499(n+4))`
-/

namespace A244168.P14952279839273134100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242451 (A167499 (n + 4)).toNat

end

end A244168.P14952279839273134100

/-!
# A244169: Number of compositions of n in which the minimal multiplicity of parts equals 6.

The programs for A244169, there is no canonical definition to state claims against.
-/

/-! ## A244169.P17914713914107146709

`A242451(A166136(n+5))`
-/

namespace A244169.P17914713914107146709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242451 (A166136 (n + 5)).toNat

end

end A244169.P17914713914107146709

/-!
# A244170: Number of compositions of n in which the minimal multiplicity of parts equals 7.

The programs for A244170, there is no canonical definition to state claims against.
-/

/-! ## A244170.P15620148391118725357

`A242451(eq[7, A002262(n)])`
-/

namespace A244170.P15620148391118725357
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242451 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A244170.P15620148391118725357

/-!
# A244171: Number of compositions of n in which the minimal multiplicity of parts equals 8.

The programs for A244171, there is no canonical definition to state claims against.
-/

/-! ## A244171.P16884633615243747108

`A242451(A167487(n+7)+1)`
-/

namespace A244171.P16884633615243747108
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242451 (A167487 (n + 7) + 1).toNat

end

end A244171.P16884633615243747108

/-!
# A244172: Number of compositions of n in which the minimal multiplicity of parts equals 9.

The programs for A244172, there is no canonical definition to state claims against.
-/

/-! ## A244172.P7907211223579840056

`A242451(eq[9, A002262(n)])`
-/

namespace A244172.P7907211223579840056
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242451 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A244172.P7907211223579840056

/-!
# A244173: Number of compositions of n in which the minimal multiplicity of parts equals 10.

The programs for A244173, there is no canonical definition to state claims against.
-/

/-! ## A244173.P6007715204782821401

`A242451(A167499(n+9)+5)`
-/

namespace A244173.P6007715204782821401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242451 (A167499 (n + 9) + 5).toNat

end

end A244173.P6007715204782821401

/-!
# A244174: Number of compositions of 3n in which the minimal multiplicity of parts equals n.

The programs for A244174, the canonical program `A244174.P4509041346285223304` is in `Seq.B000.C038`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A244174 has offset 0).

The definition of A244174 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 169 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A244174.P18103941107142864223

`A242451(C(3*n+1, 2)+n)`
-/

namespace A244174.P18103941107142864223
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242451 (Nat.choose (3 * n + 1) 2 + n)

end

end A244174.P18103941107142864223

namespace A244174

/-- `A242451(C(3*n+1, 2)+n)` -/
def P18103941107142864223.Spec : Prop :=
  ∀ n, P18103941107142864223.a n = A244174 n

end A244174

/-! ## A244174.P7305451289300615929

`A245732(C(2*n+1, 2)+n)`
-/

namespace A244174.P7305451289300615929
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245732 (Nat.choose (2 * n + 1) 2 + n)

end

end A244174.P7305451289300615929

namespace A244174

/-- `A245732(C(2*n+1, 2)+n)` -/
def P7305451289300615929.Spec : Prop :=
  ∀ n, P7305451289300615929.a n = A244174 n

end A244174

/-! ## A244174.P9097468789068464756

`or(1, ∑{#}[n, C(n, #)²])`
-/

namespace A244174.P9097468789068464756
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (∑ k ∈ Finset.range (f1 n + 1), Nat.choose n k ^ 2)

end

end A244174.P9097468789068464756

namespace A244174

/-- `or(1, ∑{#}[n, C(n, #)²])` -/
def P9097468789068464756.Spec : Prop :=
  ∀ n, (P9097468789068464756.a n : ℤ) = A244174 n

end A244174

/-! ## A244174.P12313673400600085064

`or(1, ∑{#}[n, C(n, #)^2])`
-/

namespace A244174.P12313673400600085064
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (∑ k ∈ Finset.range (f1 n + 1), Nat.choose n k ^ 2)

end

end A244174.P12313673400600085064

namespace A244174

/-- `or(1, ∑{#}[n, C(n, #)^2])` -/
def P12313673400600085064.Spec : Prop :=
  ∀ n, (P12313673400600085064.a n : ℤ) = A244174 n

end A244174

/-! ## A244174.P14070466089564457481

`∑{#}[2*n-1, C(n, #)²]+1`
-/

namespace A244174.P14070466089564457481
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose n k ^ 2 + 1

end

end A244174.P14070466089564457481

namespace A244174

/-- `∑{#}[2*n-1, C(n, #)²]+1` -/
def P14070466089564457481.Spec : Prop :=
  ∀ n, (P14070466089564457481.a n : ℤ) = A244174 n

end A244174

/-! ## A244174.P15795003807244632903

`2*floor(∑{#}[n, C(n, #)²]/2)+1`
-/

namespace A244174.P15795003807244632903
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ⌊((∑ k ∈ Finset.range (f1 n + 1), Nat.choose n k ^ 2 : ℕ) : ℚ) / 2⌋ + 1

end

end A244174.P15795003807244632903

namespace A244174

/-- `2*floor(∑{#}[n, C(n, #)²]/2)+1` -/
def P15795003807244632903.Spec : Prop :=
  ∀ n, P15795003807244632903.a n = A244174 n

end A244174

/-! ## A244174.P4509041346285223304

`floor((4-2/n)*a(n-1))-2` with `a(0)=1, a(1)=3`

The canonical program, it is in `Seq.B000.C038`.
-/

namespace A244174

/-- `floor((4-2/n)*a(n-1))-2` -/
def P4509041346285223304.Spec : Prop :=
  ∀ n, P4509041346285223304.a n = A244174 n

theorem P4509041346285223304.correct : P4509041346285223304.Spec := by
  intro n
  simp only [A244174]

end A244174

/-! ## A244174.P8741458614507638783

`record[(4-4/n)*a(n-2)]+1` with `a(0)=0, a(1)=0, a(2)=2`
-/

namespace A244174.P8741458614507638783
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [0, 0, 2] fun n f1 =>
  (4 - 4 / (n : ℚ)) * f1 (n - 2)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + 1

end

end A244174.P8741458614507638783

namespace A244174

/-- `record[(4-4/n)*a(n-2)]+1` -/
def P8741458614507638783.Spec : Prop :=
  ∀ n, P8741458614507638783.a n = (A244174 n : ℚ)

end A244174

/-! ## A244174.P13636390288114103221

`or(1, record[a(n-1)/(floor(n/2)/n-1)])` with `a(0)=1`
-/

namespace A244174.P13636390288114103221
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1] fun n f1 =>
  f1 (n - 1) / ((⌊(n : ℚ) / 2⌋ : ℚ) / (n : ℚ) - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (SequenceMachineLib.roundAway (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)))

end

end A244174.P13636390288114103221

namespace A244174

/-- `or(1, record[a(n-1)/(floor(n/2)/n-1)])` -/
def P13636390288114103221.Spec : Prop :=
  ∀ n, P13636390288114103221.a n = A244174 n

end A244174

/-! ## A244174.P7437574494424280495

`record[a(n-1)/(floor(n/2)/n-1)]+1` with `a(0)=0, a(1)=2`
-/

namespace A244174.P7437574494424280495
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [0, 2] fun n f1 =>
  f1 (n - 1) / ((⌊(n : ℚ) / 2⌋ : ℚ) / (n : ℚ) - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + 1

end

end A244174.P7437574494424280495

namespace A244174

/-- `record[a(n-1)/(floor(n/2)/n-1)]+1` -/
def P7437574494424280495.Spec : Prop :=
  ∀ n, P7437574494424280495.a n = (A244174 n : ℚ)

end A244174

/-! ## A244174.P11258828407241956124

`xor(1, record[a(n-1)/(floor(n/2)/n-1)])` with `a(0)=0, a(1)=2`
-/

namespace A244174.P11258828407241956124
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [0, 2] fun n f1 =>
  f1 (n - 1) / ((⌊(n : ℚ) / 2⌋ : ℚ) / (n : ℚ) - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (SequenceMachineLib.roundAway (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)))

end

end A244174.P11258828407241956124

namespace A244174

/-- `xor(1, record[a(n-1)/(floor(n/2)/n-1)])` -/
def P11258828407241956124.Spec : Prop :=
  ∀ n, P11258828407241956124.a n = A244174 n

end A244174

/-! ## A244174.P16740924391523382527

`or(1, A000984(n))`
-/

namespace A244174.P16740924391523382527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A000984 n)

end

end A244174.P16740924391523382527

namespace A244174

/-- `or(1, A000984(n))` -/
def P16740924391523382527.Spec : Prop :=
  ∀ n, P16740924391523382527.a n = A244174 n

end A244174

/-! ## A244174.P13556422489009311766

`record[or(1, A081668(n))]`
-/

namespace A244174.P13556422489009311766
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A081668 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A244174.P13556422489009311766

namespace A244174

/-- `record[or(1, A081668(n))]` -/
def P13556422489009311766.Spec : Prop :=
  ∀ n, P13556422489009311766.a n = A244174 n

end A244174

/-! ## A244174.P14800283292677652996

`record[or(1, A126869(n))]`
-/

namespace A244174.P14800283292677652996
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A126869 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A244174.P14800283292677652996

namespace A244174

/-- `record[or(1, A126869(n))]` -/
def P14800283292677652996.Spec : Prop :=
  ∀ n, P14800283292677652996.a n = A244174 n

end A244174

/-! ## A244174.P16528978194744420727

`record[or(1, A126930(n))]`
-/

namespace A244174.P16528978194744420727
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A126930 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A244174.P16528978194744420727

namespace A244174

/-- `record[or(1, A126930(n))]` -/
def P16528978194744420727.Spec : Prop :=
  ∀ n, P16528978194744420727.a n = A244174 n

end A244174

/-! ## A244174.P874064290410691490

`or(1, A001405(2*n))`
-/

namespace A244174.P874064290410691490
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A001405 (2 * n))

end

end A244174.P874064290410691490

namespace A244174

/-- `or(1, A001405(2*n))` -/
def P874064290410691490.Spec : Prop :=
  ∀ n, P874064290410691490.a n = A244174 n

end A244174

/-! ## A244174.P13771476245201920705

`or(1, A063886(2*n))`
-/

namespace A244174.P13771476245201920705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A063886 (2 * n))

end

end A244174.P13771476245201920705

namespace A244174

/-- `or(1, A063886(2*n))` -/
def P13771476245201920705.Spec : Prop :=
  ∀ n, P13771476245201920705.a n = A244174 n

end A244174

/-! ## A244174.P9605551148104585306

`or(1, A081668(2*n))`
-/

namespace A244174.P9605551148104585306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A081668 (2 * n))

end

end A244174.P9605551148104585306

namespace A244174

/-- `or(1, A081668(2*n))` -/
def P9605551148104585306.Spec : Prop :=
  ∀ n, P9605551148104585306.a n = A244174 n

end A244174

/-! ## A244174.P5759879471149215508

`or(1, A089849(2*n))`
-/

namespace A244174.P5759879471149215508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A089849 (2 * n))

end

end A244174.P5759879471149215508

namespace A244174

/-- `or(1, A089849(2*n))` -/
def P5759879471149215508.Spec : Prop :=
  ∀ n, P5759879471149215508.a n = A244174 n

end A244174

/-! ## A244174.P18123548734827568243

`or(1, A126869(2*n))`
-/

namespace A244174.P18123548734827568243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A126869 (2 * n))

end

end A244174.P18123548734827568243

namespace A244174

/-- `or(1, A126869(2*n))` -/
def P18123548734827568243.Spec : Prop :=
  ∀ n, P18123548734827568243.a n = A244174 n

end A244174

/-!
# A244176: Number of length n+4 0..n arrays with no five consecutive elements with pattern ababa or abbba (possibly a=b) and new values 0..n introduced in 0..n order.

The programs for A244176, there is no canonical definition to state claims against.
-/

/-! ## A244176.P14012496916489935802

`A244185((n+1)²+n²)`
-/

namespace A244176.P14012496916489935802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244185 ((n + 1) ^ 2 + n ^ 2)

end

end A244176.P14012496916489935802

/-! ## A244176.P11192525985129240073

`record[A003982(n)*A244185(n+1)]`
-/

namespace A244176.P11192525985129240073
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A244185 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A244176.P11192525985129240073

/-! ## A244176.P15224800242046957792

`record[gcd(A037012(n), A244185(n+1))]`
-/

namespace A244176.P15224800242046957792
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A037012 n) (A244185 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A244176.P15224800242046957792

/-!
# A244177: Number of length n+4 0..2 arrays with no five consecutive elements with pattern ababa or abbba (possibly a=b) and new values 0..2 introduced in 0..2 order.

The programs for A244177, the canonical program `A244177.P4437508801125677371` is in `Seq.B000.C038`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A244177 has offset 1).

The definition of A244177 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 218 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A244177.P4437508801125677371

`ogf((38+70x+84x^2+85x^3+50x^4+27x^5)/(1-x-3x^2-4x^3-5x^4-3x^5-2x^6))`

The canonical program, it is in `Seq.B000.C038`.
-/

namespace A244177

/-- `ogf((38+70x+84x^2+85x^3+50x^4+27x^5)/(1-x-3x^2-4x^3-5x^4-3x^5-2x^6))` -/
def P4437508801125677371.Spec : Prop :=
  ∀ n, P4437508801125677371.a n = A244177 (n + 1)

theorem P4437508801125677371.correct : P4437508801125677371.Spec := by
  intro n
  simp only [A244177, Nat.add_sub_cancel]

end A244177

/-! ## A244177.P16521801092474154457

`A244185(∑[n+2])`
-/

namespace A244177.P16521801092474154457
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244185 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A244177.P16521801092474154457

namespace A244177

/-- `A244185(∑[n+2])` -/
def P16521801092474154457.Spec : Prop :=
  ∀ n, P16521801092474154457.a n = A244177 (n + 1)

end A244177

/-! ## A244177.P12597347393813858141

`record[A244185(A347633(n+1)+1)]`
-/

namespace A244177.P12597347393813858141
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244185 (A347633 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A244177.P12597347393813858141

namespace A244177

/-- `record[A244185(A347633(n+1)+1)]` -/
def P12597347393813858141.Spec : Prop :=
  ∀ n, P12597347393813858141.a n = A244177 (n + 1)

end A244177

/-! ## A244177.P1699347240798965121

`record[A244185(A000096(A020986(n)))]`
-/

namespace A244177.P1699347240798965121
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244185 (A000096 (A020986 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A244177.P1699347240798965121

namespace A244177

/-- `record[A244185(A000096(A020986(n)))]` -/
def P1699347240798965121.Spec : Prop :=
  ∀ n, P1699347240798965121.a n = A244177 (n + 1)

end A244177

/-! ## A244177.P9348113224446691261

`record[A244185(A000096(A126759(n)))]`
-/

namespace A244177.P9348113224446691261
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244185 (A000096 (A126759 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A244177.P9348113224446691261

namespace A244177

/-- `record[A244185(A000096(A126759(n)))]` -/
def P9348113224446691261.Spec : Prop :=
  ∀ n, P9348113224446691261.a n = A244177 (n + 1)

end A244177

/-! ## A244177.P15113482878733514509

`record[A244185(A000096(A002260(n+1)))]`
-/

namespace A244177.P15113482878733514509
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244185 (A000096 (A002260 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A244177.P15113482878733514509

namespace A244177

/-- `record[A244185(A000096(A002260(n+1)))]` -/
def P15113482878733514509.Spec : Prop :=
  ∀ n, P15113482878733514509.a n = A244177 (n + 1)

end A244177

/-! ## A244177.P8785981952376125450

`record[A244185(A000096(A003602(n+1)))]`
-/

namespace A244177.P8785981952376125450
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244185 (A000096 (A003602 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A244177.P8785981952376125450

namespace A244177

/-- `record[A244185(A000096(A003602(n+1)))]` -/
def P8785981952376125450.Spec : Prop :=
  ∀ n, P8785981952376125450.a n = A244177 (n + 1)

end A244177

/-!
# A244178: Number of length n+4 0..3 arrays with no five consecutive elements with pattern ababa or abbba (possibly a=b) and new values 0..3 introduced in 0..3 order.

The programs for A244178, there is no canonical definition to state claims against.
-/

/-! ## A244178.P4918315830864982497

`A244185(∑[n+3]+1)`
-/

namespace A244178.P4918315830864982497
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244185 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A244178.P4918315830864982497

/-! ## A244178.P6679714328935865575

`record[A244185(A347633(n+4))]`
-/

namespace A244178.P6679714328935865575
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244185 (A347633 (n + 4)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A244178.P6679714328935865575

/-!
# A244179: Number of length n+4 0..4 arrays with no five consecutive elements with pattern ababa or abbba (possibly a=b) and new values 0..4 introduced in 0..4 order.

The programs for A244179, there is no canonical definition to state claims against.
-/

/-! ## A244179.P4118277077914748809

`A244185(∑[n+5]+2-n)`
-/

namespace A244179.P4118277077914748809
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244185 (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) + (2 - (n : ℤ))).toNat

end

end A244179.P4118277077914748809

/-!
# A244180: Number of length n+4 0..5 arrays with no five consecutive elements with pattern ababa or abbba (possibly a=b) and new values 0..5 introduced in 0..5 order.

The programs for A244180, there is no canonical definition to state claims against.
-/

/-! ## A244180.P3721151439050485128

`A244185(C(n+5, 2)+n+1)`
-/

namespace A244180.P3721151439050485128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244185 (Nat.choose (n + 5) 2 + (n + 1))

end

end A244180.P3721151439050485128

/-!
# A244181: Number of length n+4 0..6 arrays with no five consecutive elements with pattern ababa or abbba (possibly a=b) and new values 0..6 introduced in 0..6 order.

The programs for A244181, there is no canonical definition to state claims against.
-/

/-! ## A244181.P10510940381025260414

`A244185(A052905(n+3))`
-/

namespace A244181.P10510940381025260414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244185 (A052905 (n + 3)).toNat

end

end A244181.P10510940381025260414

/-!
# A244182: Number of length n+4 0..7 arrays with no five consecutive elements with pattern ababa or abbba (possibly a=b) and new values 0..7 introduced in 0..7 order.

The programs for A244182, there is no canonical definition to state claims against.
-/

/-! ## A244182.P6608279356897942813

`A244185(A055999(n+4))`
-/

namespace A244182.P6608279356897942813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244185 (A055999 (n + 4)).toNat

end

end A244182.P6608279356897942813

/-!
# A244183: Number of length n+4 0..8 arrays with no five consecutive elements with pattern ababa or abbba (possibly a=b) and new values 0..8 introduced in 0..8 order.

The programs for A244183, there is no canonical definition to state claims against.
-/

/-! ## A244183.P5644196198165504461

`A244185(A052905(n+5)-2)`
-/

namespace A244183.P5644196198165504461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244185 (A052905 (n + 5) - 2).toNat

end

end A244183.P5644196198165504461

/-!
# A244184: Number of length n+4 0..9 arrays with no five consecutive elements with pattern ababa or abbba (possibly a=b) and new values 0..9 introduced in 0..9 order.

The programs for A244184, there is no canonical definition to state claims against.
-/

/-! ## A244184.P390339645698661399

`A244185(A155212(n+5))`
-/

namespace A244184.P390339645698661399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244185 (A155212 (n + 5)).toNat

end

end A244184.P390339645698661399

/-!
# A244185: T(n,k)=Number of length n+4 0..k arrays with no five consecutive elements with pattern ababa or abbba (possibly a=b) and new values 0..k introduced in 0..k order.

The programs for A244185, there is no canonical definition to state claims against.
-/

/-! ## A244185.P9693818386419252122

`A244702(n+1)-A001222(round(3/2*11^n))`
-/

namespace A244185.P9693818386419252122
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244702 (n + 1) - A001222 (SequenceMachineLib.roundAway ((3 : ℚ) / 2 * (11 ^ n : ℚ))).toNat

end

end A244185.P9693818386419252122

/-!
# A244186: Primes which are the concatenation of five consecutive primes p, q, r, s, t while the sum (p + q + r + s + t) is another prime.

The programs for A244186, there is no canonical definition to state claims against.
-/

/-! ## A244186.P13937401078423134349

`A086041(eq[A000700(n+3), A066099(2*(n+1))])`
-/

namespace A244186.P13937401078423134349
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000700 (n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066099 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086041 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A244186.P13937401078423134349

/-!
# A244189: a(n) = most common final digit for a prime with n digits, or 0 if there is a tie.

The programs for A244189, there is no canonical definition to state claims against.
-/

/-! ## A244189.P90450243518593476

`A103506(A189680(n+1))%10`
-/

namespace A244189.P90450243518593476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A103506 (A189680 (n + 1)).toNat) 10

end

end A244189.P90450243518593476

/-!
# A244193: Numbers n such that the difference between the greatest prime divisor of n and the sum of the other distinct prime divisors is equal to +-1.

The programs for A244193, there is no canonical definition to state claims against.
-/

/-! ## A244193.P9503549140259943050

`∩[A114989(n+1), A141698(n+1)]`
-/

namespace A244193.P9503549140259943050
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114989 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141698 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A244193.P9503549140259943050

/-! ## A244193.P9126762027828077654

`∩[A114989(n+1), A364348(n+1)]`
-/

namespace A244193.P9126762027828077654
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114989 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364348 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A244193.P9126762027828077654

/-! ## A244193.P2101798569314706896

`∩[A114989(n+1), A381433(n+1)]`
-/

namespace A244193.P2101798569314706896
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114989 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381433 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A244193.P2101798569314706896

/-! ## A244193.P6570932290010944120

`∩[A114989(n+1), A383513(n+1)]`
-/

namespace A244193.P6570932290010944120
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114989 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383513 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A244193.P6570932290010944120

/-! ## A244193.P1021313066975758030

`∩[A091011(n+1), A318782(n+1)]`
-/

namespace A244193.P1021313066975758030
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091011 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318782 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A244193.P1021313066975758030

/-!
# A244197: Number of ballot sequences of length n having largest descent 1.

The programs for A244197, there is no canonical definition to state claims against.
-/

/-! ## A244197.P2167003437527887952

`record[A238128(∑[n]+1)]`
-/

namespace A244197.P2167003437527887952
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238128 (∑ j ∈ Finset.range (n + 1), f2 j + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A244197.P2167003437527887952

/-! ## A244197.P8405949499203268236

`A238128(∑[n+3]+4)`
-/

namespace A244197.P8405949499203268236
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238128 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A244197.P8405949499203268236

/-! ## A244197.P1773944449129851444

`record[A238128(n)/A097607(n)]`
-/

namespace A244197.P1773944449129851444
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A238128 n : ℚ) / (A097607 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A244197.P1773944449129851444

/-! ## A244197.P2563834104675115038

`record[A010054(n)*A238128(n+1)]`
-/

namespace A244197.P2563834104675115038
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A238128 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A244197.P2563834104675115038

/-!
# A244198: Number of ballot sequences of length n having largest descent 2.

The programs for A244198, there is no canonical definition to state claims against.
-/

/-! ## A244198.P3282374005798346925

`A238128(∑[n+4]+8)`
-/

namespace A244198.P3282374005798346925
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238128 (∑ j ∈ Finset.range (n + 1), f1 j + 8)

end

end A244198.P3282374005798346925

/-! ## A244198.P7486399041981998872

`record[A238129(∑[n+1]+2)]`
-/

namespace A244198.P7486399041981998872
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238129 (∑ j ∈ Finset.range (n + 1), f2 j + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A244198.P7486399041981998872

/-! ## A244198.P8454953301374778222

`A238129(∑[n+3]+n+9)`
-/

namespace A244198.P8454953301374778222
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238129 (∑ j ∈ Finset.range (n + 1), f1 j + (n + 9))

end

end A244198.P8454953301374778222

/-! ## A244198.P2250952739350975561

`record[gcd(A238129(n), A303913(n))]`
-/

namespace A244198.P2250952739350975561
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A238129 n) (A303913 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A244198.P2250952739350975561

/-! ## A244198.P14296782704843925977

`record[A238128(A133263(n)%A038577(n))]`
-/

namespace A244198.P14296782704843925977
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238128 (Int.tmod (A133263 n) (A038577 n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A244198.P14296782704843925977

/-!
# A244199: Number of ballot sequences of length n having largest descent 3.

The programs for A244199, there is no canonical definition to state claims against.
-/

/-! ## A244199.P11073585375805484779

`A238129(∑[n+5]+13)`
-/

namespace A244199.P11073585375805484779
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238129 (∑ j ∈ Finset.range (n + 1), f1 j + 13)

end

end A244199.P11073585375805484779

/-! ## A244199.P442846177518477314

`record[A238129(C(n+1, 2)+3)]`
-/

namespace A244199.P442846177518477314
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238129 (Nat.choose (n + 1) 2 + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A244199.P442846177518477314

/-! ## A244199.P16432602305735519354

`record[A238129((n²+n)/2+3)]`
-/

namespace A244199.P16432602305735519354
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238129 (SequenceMachineLib.roundAway ((n ^ 2 + n : ℚ) / 2 + 3)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A244199.P16432602305735519354

/-! ## A244199.P14234214559588845596

`A238128(A167614(n+4))`
-/

namespace A244199.P14234214559588845596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238128 (A167614 (n + 4)).toNat

end

end A244199.P14234214559588845596

