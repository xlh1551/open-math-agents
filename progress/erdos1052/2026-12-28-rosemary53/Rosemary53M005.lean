import Rosemary53M004

open scoped Nat BigOperators
namespace FiveSeedForest

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 6200

theorem psf13_t02626_batch : pytBlock (ppvVector false) (ppvMasks false) [] [false,false,false,false,true,false,false,true,false,true,true,true,false,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [false,false,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,false,false,true,false,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,false,true,true,true,false,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,true,false,true,false,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,true,true,false,true,false,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,true,false,false,true,false,false,true,false,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,true,false,false,true,false,false,true,false,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,false,false,true,false,false,true,false,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,true,false,false,true,false,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,true,false,false,true,false,true,true,true,false,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,true,false,false,true,false,true,true,true,false,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t02626 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,true,false,false,true,false,true,true,true,false,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02626_batch.1

theorem psf13_t02623 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02626_batch.2.1

theorem psf13_t02617 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,true,false,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02626_batch.2.2.1

theorem psf13_t02639 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,true,true,true,false,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02626_batch.2.2.2.1

theorem psf13_t02600 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,true,false,true,false,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02626_batch.2.2.2.2.1

theorem psf13_t02598 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,true,false,true,false,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02626_batch.2.2.2.2.2.1

theorem psf13_t02607 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,false,false,true,false,false,true,false,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02626_batch.2.2.2.2.2.2.1

theorem psf13_t02609 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,false,true,false,false,true,false,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02626_batch.2.2.2.2.2.2.2.1

theorem psf13_t02611 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,true,false,false,true,false,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02626_batch.2.2.2.2.2.2.2.2.1

theorem psf13_t02615 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,false,true,false,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02626_batch.2.2.2.2.2.2.2.2.2.1

theorem psf13_t02629 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,false,false,true,false,true,true,true,false,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02626_batch.2.2.2.2.2.2.2.2.2.2.1

theorem psf13_t02631 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,false,true,false,true,true,true,false,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02626_batch.2.2.2.2.2.2.2.2.2.2.2

theorem psf13_t02643_batch : pytBlock (ppvVector false) (ppvMasks false) [] [true,true,true,true,false,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [false,false,false,true,false,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t02643 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,true,true,false,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02643_batch.1

theorem psf13_t02619 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,false,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02643_batch.2

theorem psf13_t02604_batch : pytBlock (ppvVector false) (ppvMasks false) [] [false,false,false,false,true,false,false,true,false,false,true,false,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [false,false,true,true,true,false,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,false,false,true,false,true,true,true,false,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,true,false,true,true,true,false,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t02604 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,true,false,false,true,false,false,true,false,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02604_batch.1

theorem psf13_t02641 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,true,true,false,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02604_batch.2.1

theorem psf13_t02633 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,true,false,true,true,true,false,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02604_batch.2.2.1

theorem psf13_t02637 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,true,true,true,false,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02604_batch.2.2.2

theorem psf13_t02596 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,true,false,true,false,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_nil false)
    decide +kernel

theorem psf13_t02602_batch : pytBlock (ppvVector false) (ppvMasks false) [] [false,true,false,true,false,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,true,false,false,true,false,false,true,false,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t02602 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,true,false,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02602_batch.1

theorem psf13_t02605 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,true,false,false,true,false,false,true,false,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02602_batch.2

theorem psf13_t02613_batch : pytBlock (ppvVector false) (ppvMasks false) [] [false,false,false,true,false,false,true,false,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [false,false,false,true,false,true,true,true,false,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t02613 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,false,false,true,false,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02613_batch.1

theorem psf13_t02635 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,false,true,true,true,false,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02613_batch.2

theorem psf13_t02645_batch : pytBlock (ppvVector false) (ppvMasks false) [] [false,false,true,true,false,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,true,false,false,true,false,true,true,true,false,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t02645 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,true,false,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02645_batch.1

theorem psf13_t02627 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,true,false,false,true,false,true,true,true,false,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02645_batch.2

theorem psf13_t02597 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,true,false,true,false,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02595 psf13_t02596

theorem psf13_t02599 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,true,false,true,false,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02597 psf13_t02598

theorem psf13_t02601 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,true,false,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02599 psf13_t02600

theorem psf13_t02603 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02602 psf13_t02601

theorem psf13_t02606 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,false,false,true,false,false,true,false,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02604 psf13_t02605

theorem psf13_t02608 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,false,true,false,false,true,false,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02606 psf13_t02607

theorem psf13_t02610 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,true,false,false,true,false,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02608 psf13_t02609

theorem psf13_t02612 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,false,false,true,false,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02610 psf13_t02611

theorem psf13_t02614 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,false,true,false,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02613 psf13_t02612

theorem psf13_t02616 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,true,false,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02614 psf13_t02615

theorem psf13_t02618 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,false,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02616 psf13_t02617

theorem psf13_t02620 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02619 psf13_t02618

theorem psf13_t02621 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02620 psf13_t02603

theorem psf13_t02622 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02621 psf13_t02594

theorem psf13_t02624 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02623 psf13_t02622

theorem psf13_t02628 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,false,false,true,false,true,true,true,false,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02626 psf13_t02627

theorem psf13_t02630 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,false,true,false,true,true,true,false,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02628 psf13_t02629

theorem psf13_t02632 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,true,false,true,true,true,false,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02630 psf13_t02631

theorem psf13_t02634 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,false,true,true,true,false,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02632 psf13_t02633

theorem psf13_t02636 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,true,true,true,false,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02635 psf13_t02634

theorem psf13_t02638 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,true,true,true,false,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02636 psf13_t02637

theorem psf13_t02640 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,true,true,false,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02638 psf13_t02639

theorem psf13_t02642 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,true,true,false,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02641 psf13_t02640

theorem psf13_t02644 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,true,false,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02642 psf13_t02643

#print axioms psf13_t02626_batch
#print axioms psf13_t02626
#print axioms psf13_t02623
#print axioms psf13_t02617
#print axioms psf13_t02639
#print axioms psf13_t02600
#print axioms psf13_t02598
#print axioms psf13_t02607
#print axioms psf13_t02609
#print axioms psf13_t02611
#print axioms psf13_t02615
#print axioms psf13_t02629
#print axioms psf13_t02631
#print axioms psf13_t02643_batch
#print axioms psf13_t02643
#print axioms psf13_t02619
#print axioms psf13_t02604_batch
#print axioms psf13_t02604
#print axioms psf13_t02641
#print axioms psf13_t02633
#print axioms psf13_t02637
#print axioms psf13_t02596
#print axioms psf13_t02602_batch
#print axioms psf13_t02602
#print axioms psf13_t02605
#print axioms psf13_t02613_batch
#print axioms psf13_t02613
#print axioms psf13_t02635
#print axioms psf13_t02645_batch
#print axioms psf13_t02645
#print axioms psf13_t02627
#print axioms psf13_t02597
#print axioms psf13_t02599
#print axioms psf13_t02601
#print axioms psf13_t02603
#print axioms psf13_t02606
#print axioms psf13_t02608
#print axioms psf13_t02610
#print axioms psf13_t02612
#print axioms psf13_t02614
#print axioms psf13_t02616
#print axioms psf13_t02618
#print axioms psf13_t02620
#print axioms psf13_t02621
#print axioms psf13_t02622
#print axioms psf13_t02624
#print axioms psf13_t02628
#print axioms psf13_t02630
#print axioms psf13_t02632
#print axioms psf13_t02634
#print axioms psf13_t02636
#print axioms psf13_t02638
#print axioms psf13_t02640
#print axioms psf13_t02642
#print axioms psf13_t02644

end FiveSeedForest
