import Santolina53ThirtyEight

open scoped Nat BigOperators
namespace FiveSeedForest

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 6200

theorem psf13_t02282 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,true,true,false,false,true,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_nil false)
    decide +kernel

theorem psf13_t02278_batch : pytBlock (ppvVector false) (ppvMasks false) [] [false,false,true,true,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,true,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t02278 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,true,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02278_batch.1

theorem psf13_t02280 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,true,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02278_batch.2.1

theorem psf13_t02264 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02278_batch.2.2.1

theorem psf13_t02266 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02278_batch.2.2.2.1

theorem psf13_t02268 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02278_batch.2.2.2.2

theorem psf13_t02275 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,true,true,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_nil false)
    decide +kernel

def psf13_k02270 : PnxKey :=
  (5,335654,16,2245021290223986386440723638648995344706823745690702708736,2245020783412495824445445939523586186707701230620497462621,[335653, 9241, 9157, 8053, 7207, 6793, 5323, 4597, 3001, 1933, 1291, 1213, 1153, 373])

theorem psf13_t02270 : pnxDone false psf13_k02270 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k02271 : PnxKey :=
  (5,351158,16,18553897401067819586000425353586004298027682454256484352,18553890772004097722689635863831290799237200253061962501,[351157, 9157, 8053, 7207, 6793, 5323, 4597, 3001, 1933, 1291, 1213, 1153, 373, 73])

theorem psf13_t02271 : pnxDone false psf13_k02271 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k02272 : PnxKey :=
  (5,561374,16,274097018597344350889827737686089741030229358775410200936448,274096628374816535657293990616379658977131159338484372027273,[561373, 9241, 9157, 8053, 7207, 6793, 5323, 4597, 3001, 1933, 1291, 1213, 1153, 373, 73])

theorem psf13_t02272 : pnxDone false psf13_k02272 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k02273 : PnxKey :=
  (5,666434,16,282214924879151397708681211208350038559049693374013505536,282214443847851802203016040244591738998923730164995113831,[666433, 9241, 9157, 8053, 7207, 6793, 5323, 4597, 3001, 1933, 1291, 1213, 373, 73])

theorem psf13_t02273 : pnxDone false psf13_k02273 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k02274 : PnxKey :=
  (5,518738,16,3469582005901690216214667106034696243224948471690579410944,3469577574364766274142961906536451379457356447322586987687,[518737, 9241, 9157, 8053, 7207, 6793, 5323, 4597, 3001, 1933, 1291, 1213, 1153, 373])

theorem psf13_t02274 : pnxDone false psf13_k02274 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

theorem psf13_t02276 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,true,true,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_cons psf13_t02270 (pnx_cons psf13_t02271 (pnx_cons psf13_t02272 (pnx_cons psf13_t02273 (pnx_cons psf13_t02274 (pnx_nil false))))))
    decide +kernel

theorem psf13_t02277 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,true,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02275 psf13_t02276

theorem psf13_t02279 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,true,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02278 psf13_t02277

theorem psf13_t02281 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02279 psf13_t02280

#print axioms psf13_t02282
#print axioms psf13_t02278_batch
#print axioms psf13_t02278
#print axioms psf13_t02280
#print axioms psf13_t02264
#print axioms psf13_t02266
#print axioms psf13_t02268
#print axioms psf13_t02275
#print axioms psf13_t02270
#print axioms psf13_t02271
#print axioms psf13_t02272
#print axioms psf13_t02273
#print axioms psf13_t02274
#print axioms psf13_t02276
#print axioms psf13_t02277
#print axioms psf13_t02279
#print axioms psf13_t02281

end FiveSeedForest
