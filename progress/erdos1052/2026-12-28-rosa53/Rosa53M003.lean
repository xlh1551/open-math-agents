import Rosa53M002

open scoped Nat BigOperators
namespace FiveSeedForest

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 6200

theorem psf13_t03557 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_nil false)
    decide +kernel

theorem psf13_t03553_batch : pytBlock (ppvVector false) (ppvMasks false) [] [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,true,false,false,false,true,false,false,false,false,false,false,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,false,false,false,true,false,false,false,false,false,false,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,true,false,false,false,true,false,false,false,false,false,false,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t03553 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03553_batch.1

theorem psf13_t03564 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03553_batch.2.1

theorem psf13_t03589 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,true,false,false,false,true,false,false,false,false,false,false,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03553_batch.2.2.1

theorem psf13_t03576 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03553_batch.2.2.2.1

theorem psf13_t03597 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,false,true,false,false,false,false,false,false,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03553_batch.2.2.2.2.1

theorem psf13_t03562 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03553_batch.2.2.2.2.2.1

theorem psf13_t03568 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03553_batch.2.2.2.2.2.2.1

theorem psf13_t03578 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03553_batch.2.2.2.2.2.2.2.1

theorem psf13_t03582 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03553_batch.2.2.2.2.2.2.2.2.1

theorem psf13_t03595 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,false,false,true,false,false,false,false,false,false,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03553_batch.2.2.2.2.2.2.2.2.2.1

theorem psf13_t03570 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03553_batch.2.2.2.2.2.2.2.2.2.2.1

theorem psf13_t03584 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03553_batch.2.2.2.2.2.2.2.2.2.2.2

theorem psf13_t03587_batch : pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,true,false,false,false,true,false,false,false,false,false,false,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,true,false,false,false,true,false,false,false,false,false,false,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,true,false,false,false,true,false,false,false,false,false,false,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t03587 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,true,false,false,false,true,false,false,false,false,false,false,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03587_batch.1

theorem psf13_t03591 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,true,false,false,false,true,false,false,false,false,false,false,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03587_batch.2.1

theorem psf13_t03593 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,false,false,false,true,false,false,false,false,false,false,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03587_batch.2.2.1

theorem psf13_t03560 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03587_batch.2.2.2.1

theorem psf13_t03572 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03587_batch.2.2.2.2.1

theorem psf13_t03580 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03587_batch.2.2.2.2.2

theorem psf13_t03586 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,true,false,false,false,true,false,false,false,false,false,false,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_nil false)
    decide +kernel

theorem psf13_t03554 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_cons psf13_t03552 (pnx_nil false))
    decide +kernel

theorem psf13_t03555 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03553 psf13_t03554

theorem psf13_t03556 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03555 psf13_t03551

theorem psf13_t03558 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03556 psf13_t03557

theorem psf13_t03559 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03558 psf13_t03546

theorem psf13_t03561 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03559 psf13_t03560

theorem psf13_t03563 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03561 psf13_t03562

theorem psf13_t03565 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03563 psf13_t03564

theorem psf13_t03566 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_cons psf13_t03523 (pnx_nil false))
    decide +kernel

theorem psf13_t03567 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03565 psf13_t03566

theorem psf13_t03569 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03567 psf13_t03568

theorem psf13_t03571 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03569 psf13_t03570

theorem psf13_t03573 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03571 psf13_t03572

theorem psf13_t03574 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_cons psf13_t03520 (pnx_nil false))
    decide +kernel

theorem psf13_t03575 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03573 psf13_t03574

theorem psf13_t03577 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03575 psf13_t03576

theorem psf13_t03579 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03577 psf13_t03578

theorem psf13_t03581 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03579 psf13_t03580

theorem psf13_t03583 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03581 psf13_t03582

theorem psf13_t03585 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03583 psf13_t03584

theorem psf13_t03588 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,true,false,false,false,true,false,false,false,false,false,false,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03586 psf13_t03587

theorem psf13_t03590 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,true,false,false,false,true,false,false,false,false,false,false,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03588 psf13_t03589

theorem psf13_t03592 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,false,false,false,true,false,false,false,false,false,false,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03590 psf13_t03591

theorem psf13_t03594 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,false,false,true,false,false,false,false,false,false,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03592 psf13_t03593

theorem psf13_t03596 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,false,true,false,false,false,false,false,false,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03594 psf13_t03595

theorem psf13_t03598 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,true,false,false,false,false,false,false,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03596 psf13_t03597

#print axioms psf13_t03557
#print axioms psf13_t03553_batch
#print axioms psf13_t03553
#print axioms psf13_t03564
#print axioms psf13_t03589
#print axioms psf13_t03576
#print axioms psf13_t03597
#print axioms psf13_t03562
#print axioms psf13_t03568
#print axioms psf13_t03578
#print axioms psf13_t03582
#print axioms psf13_t03595
#print axioms psf13_t03570
#print axioms psf13_t03584
#print axioms psf13_t03587_batch
#print axioms psf13_t03587
#print axioms psf13_t03591
#print axioms psf13_t03593
#print axioms psf13_t03560
#print axioms psf13_t03572
#print axioms psf13_t03580
#print axioms psf13_t03586
#print axioms psf13_t03554
#print axioms psf13_t03555
#print axioms psf13_t03556
#print axioms psf13_t03558
#print axioms psf13_t03559
#print axioms psf13_t03561
#print axioms psf13_t03563
#print axioms psf13_t03565
#print axioms psf13_t03566
#print axioms psf13_t03567
#print axioms psf13_t03569
#print axioms psf13_t03571
#print axioms psf13_t03573
#print axioms psf13_t03574
#print axioms psf13_t03575
#print axioms psf13_t03577
#print axioms psf13_t03579
#print axioms psf13_t03581
#print axioms psf13_t03583
#print axioms psf13_t03585
#print axioms psf13_t03588
#print axioms psf13_t03590
#print axioms psf13_t03592
#print axioms psf13_t03594
#print axioms psf13_t03596
#print axioms psf13_t03598

end FiveSeedForest
