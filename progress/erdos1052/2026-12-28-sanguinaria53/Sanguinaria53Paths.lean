import Sanguinaria53M010

open scoped Nat BigOperators
namespace FiveSeedForest

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 6200

theorem psf13_t02542 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,true,false,false,false,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_nil false)
    decide +kernel

theorem psf13_t02545 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,true,false,false,false,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_nil false)
    decide +kernel

theorem psf13_t02514_batch : pytBlock (ppvVector false) (ppvMasks false) [] [false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [false,false,false,false,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t02514 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02514_batch.1

theorem psf13_t02552 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02514_batch.2.1

theorem psf13_t02520 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02514_batch.2.2

theorem psf13_t02532_batch : pytBlock (ppvVector false) (ppvMasks false) [] [false,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [false,false,true,false,false,false,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,false,true,false,false,false,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t02532 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02532_batch.1

theorem psf13_t02549 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,false,false,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02532_batch.2.1

theorem psf13_t02518 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02532_batch.2.2.1

theorem psf13_t02522 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02532_batch.2.2.2.1

theorem psf13_t02561 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02532_batch.2.2.2.2.1

theorem psf13_t02524 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02532_batch.2.2.2.2.2.1

theorem psf13_t02530 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02532_batch.2.2.2.2.2.2.1

theorem psf13_t02535 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02532_batch.2.2.2.2.2.2.2.1

theorem psf13_t02537 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02532_batch.2.2.2.2.2.2.2.2.1

theorem psf13_t02539 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02532_batch.2.2.2.2.2.2.2.2.2.1

theorem psf13_t02547 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,true,false,false,false,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02532_batch.2.2.2.2.2.2.2.2.2.2.1

theorem psf13_t02554 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02532_batch.2.2.2.2.2.2.2.2.2.2.2

theorem psf13_t02516_batch : pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [false,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t02516 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02516_batch.1

theorem psf13_t02526 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02516_batch.2.1

theorem psf13_t02556 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02516_batch.2.2.1

theorem psf13_t02559 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02516_batch.2.2.2

theorem psf13_t02528_batch : pytBlock (ppvVector false) (ppvMasks false) [] [false,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [false,true,true,false,false,false,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [false,false,true,false,true,false,false,false,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t02528 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02528_batch.1

theorem psf13_t02541 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,true,false,false,false,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02528_batch.2.1

theorem psf13_t02544 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,true,false,false,false,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02528_batch.2.2

theorem psf13_t02515 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02514 psf13_t02513

theorem psf13_t02517 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02515 psf13_t02516

theorem psf13_t02519 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02517 psf13_t02518

theorem psf13_t02521 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02519 psf13_t02520

theorem psf13_t02523 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02521 psf13_t02522

theorem psf13_t02525 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02523 psf13_t02524

theorem psf13_t02527 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02526 psf13_t02525

theorem psf13_t02529 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02528 psf13_t02527

theorem psf13_t02531 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02529 psf13_t02530

theorem psf13_t02533 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02532 psf13_t02531

theorem psf13_t02534 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02533 psf13_t02486

theorem psf13_t02536 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02534 psf13_t02535

theorem psf13_t02538 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02536 psf13_t02537

theorem psf13_t02540 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02538 psf13_t02539

theorem psf13_t02543 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,false,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02541 psf13_t02542

theorem psf13_t02546 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,true,false,false,false,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02544 psf13_t02545

theorem psf13_t02548 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,false,false,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02546 psf13_t02547

theorem psf13_t02550 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,false,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02549 psf13_t02548

theorem psf13_t02551 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02550 psf13_t02543

theorem psf13_t02553 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02552 psf13_t02551

theorem psf13_t02555 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02553 psf13_t02554

theorem psf13_t02557 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02555 psf13_t02556

theorem psf13_t02558 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02557 psf13_t02540

theorem psf13_t02560 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02558 psf13_t02559

theorem psf13_t02562 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02560 psf13_t02561

#print axioms psf13_t02542
#print axioms psf13_t02545
#print axioms psf13_t02514_batch
#print axioms psf13_t02514
#print axioms psf13_t02552
#print axioms psf13_t02520
#print axioms psf13_t02532_batch
#print axioms psf13_t02532
#print axioms psf13_t02549
#print axioms psf13_t02518
#print axioms psf13_t02522
#print axioms psf13_t02561
#print axioms psf13_t02524
#print axioms psf13_t02530
#print axioms psf13_t02535
#print axioms psf13_t02537
#print axioms psf13_t02539
#print axioms psf13_t02547
#print axioms psf13_t02554
#print axioms psf13_t02516_batch
#print axioms psf13_t02516
#print axioms psf13_t02526
#print axioms psf13_t02556
#print axioms psf13_t02559
#print axioms psf13_t02528_batch
#print axioms psf13_t02528
#print axioms psf13_t02541
#print axioms psf13_t02544
#print axioms psf13_t02515
#print axioms psf13_t02517
#print axioms psf13_t02519
#print axioms psf13_t02521
#print axioms psf13_t02523
#print axioms psf13_t02525
#print axioms psf13_t02527
#print axioms psf13_t02529
#print axioms psf13_t02531
#print axioms psf13_t02533
#print axioms psf13_t02534
#print axioms psf13_t02536
#print axioms psf13_t02538
#print axioms psf13_t02540
#print axioms psf13_t02543
#print axioms psf13_t02546
#print axioms psf13_t02548
#print axioms psf13_t02550
#print axioms psf13_t02551
#print axioms psf13_t02553
#print axioms psf13_t02555
#print axioms psf13_t02557
#print axioms psf13_t02558
#print axioms psf13_t02560
#print axioms psf13_t02562

end FiveSeedForest
