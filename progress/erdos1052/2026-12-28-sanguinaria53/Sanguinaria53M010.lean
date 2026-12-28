import Sanguinaria53M009

open scoped Nat BigOperators
namespace FiveSeedForest

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 6200

theorem psf13_t02506_batch : pytBlock (ppvVector false) (ppvMasks false) [] [false,false,false,false,true,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,true,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,true,true,false,true,true,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,true,true,false,true,true,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,true,true,false,true,true,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,true,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,true,true,false,true,true,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t02506 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,true,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02506_batch.1

theorem psf13_t02508 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02506_batch.2.1

theorem psf13_t02469 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,true,true,false,true,true,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02506_batch.2.2.1

theorem psf13_t02471 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,true,true,false,true,true,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02506_batch.2.2.2.1

theorem psf13_t02475 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,true,false,true,true,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02506_batch.2.2.2.2.1

theorem psf13_t02510 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02506_batch.2.2.2.2.2.1

theorem psf13_t02473 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,true,false,true,true,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02506_batch.2.2.2.2.2.2

theorem psf13_t02485_batch : pytBlock (ppvVector false) (ppvMasks false) [] [false,true,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [false,true,false,true,true,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,true,false,false,false,true,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,true,false,true,true,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,true,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t02485 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02485_batch.1

theorem psf13_t02479 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,true,true,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02485_batch.2.1

theorem psf13_t02502 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,false,false,true,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02485_batch.2.2.1

theorem psf13_t02477 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,true,false,true,true,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02485_batch.2.2.2.1

theorem psf13_t02483 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,true,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02485_batch.2.2.2.2

theorem psf13_t02496_batch : pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,true,false,false,false,true,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [false,false,true,true,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,true,false,false,false,true,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,true,false,false,false,true,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,false,false,false,true,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t02496 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,true,false,false,false,true,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02496_batch.1

theorem psf13_t02481 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,true,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02496_batch.2.1

theorem psf13_t02498 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,true,false,false,false,true,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02496_batch.2.2.1

theorem psf13_t02500 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,false,false,false,true,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02496_batch.2.2.2.1

theorem psf13_t02504 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,false,true,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02496_batch.2.2.2.2.1

theorem psf13_t02512 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02496_batch.2.2.2.2.2

theorem psf13_t02467 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,true,true,false,true,true,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_cons psf13_t02465 (pnx_nil false))
    decide +kernel

theorem psf13_t02468 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,true,true,false,true,true,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02466 psf13_t02467

theorem psf13_t02470 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,true,true,false,true,true,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02468 psf13_t02469

theorem psf13_t02472 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,true,false,true,true,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02470 psf13_t02471

theorem psf13_t02474 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,true,false,true,true,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02472 psf13_t02473

theorem psf13_t02476 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,true,false,true,true,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02474 psf13_t02475

theorem psf13_t02478 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,true,true,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02476 psf13_t02477

theorem psf13_t02480 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,true,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02479 psf13_t02478

theorem psf13_t02482 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,true,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02481 psf13_t02480

theorem psf13_t02484 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02482 psf13_t02483

theorem psf13_t02486 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02485 psf13_t02484

def psf13_k02487 : PnxKey :=
  (3,67926254,15,1399872507432785937378896867184821125002046937378340471832576,1399872504856937169079210336290207059511647521893272008737949,[67926253, 73453, 22153, 18481, 18313, 14173, 12553, 8053, 4597, 3001, 1291, 1213, 1153])

theorem psf13_t02487 : pnxDone false psf13_k02487 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k02488 : PnxKey :=
  (3,77900162,15,1605421893483329946086559256493850505692704435666864189734912,1605421887503191215212484351471547495457367380253067336684747,[77900161, 73453, 22153, 18481, 18313, 14173, 12553, 8053, 4597, 3001, 1291, 1213, 1153])

theorem psf13_t02488 : pnxDone false psf13_k02488 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k02489 : PnxKey :=
  (3,78713162,15,1622176775407154817849897109871708100378910138196762177830912,1622176769149523278783388732617075384267237116854459048100247,[78713161, 73453, 22153, 18481, 18313, 14173, 12553, 8053, 4597, 3001, 1291, 1213, 1153])

theorem psf13_t02489 : pnxDone false psf13_k02489 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k02490 : PnxKey :=
  (3,79623914,15,115779736120392473685536184167832348766651241250555953152,115779735656941615180001000338961475195385215530896229683,[79623913, 73453, 22153, 18481, 18313, 12553, 8053, 4597, 3001, 1291, 1213, 1153])

theorem psf13_t02490 : pnxDone false psf13_k02490 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k02491 : PnxKey :=
  (3,74039282,15,41217421150129583229363909835522223462231647817039872,41217421024187118255607333691335519827477826817691787,[74039281, 73453, 22153, 18481, 18313, 14173, 12553, 3001, 1291, 1213, 1153])

theorem psf13_t02491 : pnxDone false psf13_k02491 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k02492 : PnxKey :=
  (3,82994714,15,1710414042579007496014795895610543205229972128452961182416896,1710414034859998481054154778007477873061425789037930001106959,[82994713, 73453, 22153, 18481, 18313, 14173, 12553, 8053, 4597, 3001, 1291, 1213, 1153])

theorem psf13_t02492 : pnxDone false psf13_k02492 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k02493 : PnxKey :=
  (3,84203174,15,94758851378633927960702495698139104479208673753596690432,94758850934606184869641260156380360083371523853873418313,[84203173, 73453, 22153, 18481, 14173, 12553, 8053, 4597, 3001, 1291, 1213, 1153])

theorem psf13_t02493 : pnxDone false psf13_k02493 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k02494 : PnxKey :=
  (4,73454,16,41217421706826252800339122700756690494970977933328384,41217421024187118255607333691335519827477826817691787,[73453, 22153, 18481, 18313, 14173, 12553, 8053, 4597, 3001, 1291, 1213, 1153])

theorem psf13_t02494 : pnxDone false psf13_k02494 = true :=
  by
    apply pyt_done (pnx_cons psf13_t02487 (pnx_cons psf13_t02488 (pnx_cons psf13_t02489 (pnx_cons psf13_t02490 (pnx_cons psf13_t02491 (pnx_cons psf13_t02492 (pnx_cons psf13_t02493 (pnx_nil false))))))))
    decide +kernel

theorem psf13_t02495 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,true,false,false,false,true,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_cons psf13_t02494 (pnx_nil false))
    decide +kernel

theorem psf13_t02497 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,true,false,false,false,true,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02495 psf13_t02496

theorem psf13_t02499 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,false,false,false,true,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02497 psf13_t02498

theorem psf13_t02501 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,false,false,true,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02499 psf13_t02500

theorem psf13_t02503 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,false,true,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02501 psf13_t02502

theorem psf13_t02505 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,true,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02503 psf13_t02504

theorem psf13_t02507 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02506 psf13_t02505

theorem psf13_t02509 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02507 psf13_t02508

theorem psf13_t02511 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02509 psf13_t02510

theorem psf13_t02513 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02511 psf13_t02512

#print axioms psf13_t02506_batch
#print axioms psf13_t02506
#print axioms psf13_t02508
#print axioms psf13_t02469
#print axioms psf13_t02471
#print axioms psf13_t02475
#print axioms psf13_t02510
#print axioms psf13_t02473
#print axioms psf13_t02485_batch
#print axioms psf13_t02485
#print axioms psf13_t02479
#print axioms psf13_t02502
#print axioms psf13_t02477
#print axioms psf13_t02483
#print axioms psf13_t02496_batch
#print axioms psf13_t02496
#print axioms psf13_t02481
#print axioms psf13_t02498
#print axioms psf13_t02500
#print axioms psf13_t02504
#print axioms psf13_t02512
#print axioms psf13_t02467
#print axioms psf13_t02468
#print axioms psf13_t02470
#print axioms psf13_t02472
#print axioms psf13_t02474
#print axioms psf13_t02476
#print axioms psf13_t02478
#print axioms psf13_t02480
#print axioms psf13_t02482
#print axioms psf13_t02484
#print axioms psf13_t02486
#print axioms psf13_t02487
#print axioms psf13_t02488
#print axioms psf13_t02489
#print axioms psf13_t02490
#print axioms psf13_t02491
#print axioms psf13_t02492
#print axioms psf13_t02493
#print axioms psf13_t02494
#print axioms psf13_t02495
#print axioms psf13_t02497
#print axioms psf13_t02499
#print axioms psf13_t02501
#print axioms psf13_t02503
#print axioms psf13_t02505
#print axioms psf13_t02507
#print axioms psf13_t02509
#print axioms psf13_t02511
#print axioms psf13_t02513

end FiveSeedForest
