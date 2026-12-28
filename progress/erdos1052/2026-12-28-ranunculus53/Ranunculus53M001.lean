import Quince53Complete

open scoped Nat BigOperators
namespace FiveSeedForest

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 6200

theorem psf13_t03067 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_nil false)
    decide +kernel

theorem psf13_t03084_batch : pytBlock (ppvVector false) (ppvMasks false) [] [false,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,false,false,true,true,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,true,false,false,true,true,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,true,false,false,true,true,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,true,false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t03084 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03084_batch.1

theorem psf13_t03069 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03084_batch.2.1

theorem psf13_t03079 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,true,true,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03084_batch.2.2.1

theorem psf13_t03072 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03084_batch.2.2.2.1

theorem psf13_t03074 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,true,false,false,true,true,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03084_batch.2.2.2.2.1

theorem psf13_t03077 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,false,true,true,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03084_batch.2.2.2.2.2.1

theorem psf13_t03060 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03084_batch.2.2.2.2.2.2

theorem psf13_t03057_batch : pytBlock (ppvVector false) (ppvMasks false) [] [false,false,false,false,true,false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t03057 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,true,false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03057_batch.1

theorem psf13_t03064 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03057_batch.2

theorem psf13_t03066 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_nil false)
    decide +kernel

theorem psf13_t03058 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,true,false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_nil false)
    decide +kernel

theorem psf13_t03059 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03057 psf13_t03058

theorem psf13_t03061 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03059 psf13_t03060

theorem psf13_t03062 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_cons psf13_t03056 (pnx_nil false))
    decide +kernel

theorem psf13_t03063 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03061 psf13_t03062

theorem psf13_t03065 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03063 psf13_t03064

theorem psf13_t03068 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03066 psf13_t03067

theorem psf13_t03070 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03068 psf13_t03069

theorem psf13_t03071 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03070 psf13_t03065

theorem psf13_t03073 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03071 psf13_t03072

theorem psf13_t03075 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,false,false,true,true,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03073 psf13_t03074

theorem psf13_t03076 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,false,true,true,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03075 psf13_t03051

theorem psf13_t03078 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,true,true,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03076 psf13_t03077

theorem psf13_t03080 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,true,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03078 psf13_t03079

def psf13_k03081 : PnxKey :=
  (5,305414,16,230160373259532945090547574870680563775308458602954489856,230160248337009509766587962244717086691363946940876080281,[305413, 9241, 9157, 8053, 6277, 4597, 3343, 3001, 2887, 1801, 1291, 1153, 631, 373])

theorem psf13_t03081 : pnxDone false psf13_k03081 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k03082 : PnxKey :=
  (5,364718,16,841979535258334272503929018437207889928471050998064873472,841978629992351244589163558085104279162078236277382116471,[364717, 9241, 9157, 8053, 6277, 4597, 3343, 3001, 2887, 1933, 1801, 1291, 1153, 373])

theorem psf13_t03082 : pnxDone false psf13_k03082 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k03083 : PnxKey :=
  (5,351158,16,55355050090419611840016037857141378356247584673986772992,55354996435483299817280649147463603128302721416160069941,[351157, 9157, 8053, 6277, 4597, 3343, 3001, 2887, 1933, 1801, 1291, 1153, 631, 373])

theorem psf13_t03083 : pnxDone false psf13_k03083 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

#print axioms psf13_t03067
#print axioms psf13_t03084_batch
#print axioms psf13_t03084
#print axioms psf13_t03069
#print axioms psf13_t03079
#print axioms psf13_t03072
#print axioms psf13_t03074
#print axioms psf13_t03077
#print axioms psf13_t03060
#print axioms psf13_t03057_batch
#print axioms psf13_t03057
#print axioms psf13_t03064
#print axioms psf13_t03066
#print axioms psf13_t03058
#print axioms psf13_t03059
#print axioms psf13_t03061
#print axioms psf13_t03062
#print axioms psf13_t03063
#print axioms psf13_t03065
#print axioms psf13_t03068
#print axioms psf13_t03070
#print axioms psf13_t03071
#print axioms psf13_t03073
#print axioms psf13_t03075
#print axioms psf13_t03076
#print axioms psf13_t03078
#print axioms psf13_t03080
#print axioms psf13_t03081
#print axioms psf13_t03082
#print axioms psf13_t03083

end FiveSeedForest
