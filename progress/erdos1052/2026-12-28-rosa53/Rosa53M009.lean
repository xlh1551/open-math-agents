import Rosa53M008

open scoped Nat BigOperators
namespace FiveSeedForest

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 6200

theorem psf13_t03785 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_nil false)
    decide +kernel

theorem psf13_t03783_batch : pytBlock (ppvVector false) (ppvMasks false) [] [false,true,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,false,false,false,true,true,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,true,true,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,true,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,true,true,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,false,false,true,true,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,false,true,true,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,true,true,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,true,true,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t03783 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03783_batch.1

theorem psf13_t03760 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03783_batch.2.1

theorem psf13_t03765 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,false,true,true,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03783_batch.2.2.1

theorem psf13_t03775 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,true,true,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03783_batch.2.2.2.1

theorem psf13_t03781 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,true,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03783_batch.2.2.2.2.1

theorem psf13_t03779 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,true,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03783_batch.2.2.2.2.2.1

theorem psf13_t03767 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,true,true,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03783_batch.2.2.2.2.2.2.1

theorem psf13_t03758 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03783_batch.2.2.2.2.2.2.2.1

theorem psf13_t03769 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,true,true,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03783_batch.2.2.2.2.2.2.2.2.1

theorem psf13_t03771 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,true,true,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03783_batch.2.2.2.2.2.2.2.2.2.1

theorem psf13_t03777 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,true,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03783_batch.2.2.2.2.2.2.2.2.2.2

theorem psf13_t03750_batch : pytBlock (ppvVector false) (ppvMasks false) [] [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t03750 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03750_batch.1

theorem psf13_t03754 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03750_batch.2.1

theorem psf13_t03787 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03750_batch.2.2

theorem psf13_t03756_batch : pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,true,true,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t03756 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03756_batch.1

theorem psf13_t03762 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03756_batch.2.1

theorem psf13_t03773 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,true,true,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03756_batch.2.2

theorem psf13_t03747 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_cons psf13_t03744 (pnx_nil false))
    decide +kernel

theorem psf13_t03748 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03746 psf13_t03747

def psf13_k03749 : PnxKey :=
  (5,22154,17,16236647561064019063677850582630266624440790001382148152492032,16236194398437661847464414620629077446468886909050221331262583,[22153, 18481, 9157, 8053, 6793, 5323, 4597, 3001, 2887, 1933, 1801, 1291, 1153, 631, 373, 73])

theorem psf13_t03749 : pnxDone false psf13_k03749 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

theorem psf13_t03751 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_cons psf13_t03749 (pnx_nil false))
    decide +kernel

theorem psf13_t03752 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03750 psf13_t03751

theorem psf13_t03753 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03752 psf13_t03748

theorem psf13_t03755 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03753 psf13_t03754

theorem psf13_t03757 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03755 psf13_t03756

theorem psf13_t03759 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03757 psf13_t03758

theorem psf13_t03761 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03759 psf13_t03760

theorem psf13_t03763 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03761 psf13_t03762

theorem psf13_t03764 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,false,true,true,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03763 psf13_t03743

theorem psf13_t03766 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,true,true,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03764 psf13_t03765

theorem psf13_t03768 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,true,true,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03766 psf13_t03767

theorem psf13_t03770 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,true,true,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03768 psf13_t03769

theorem psf13_t03772 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,true,true,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03770 psf13_t03771

theorem psf13_t03774 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,true,true,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03772 psf13_t03773

theorem psf13_t03776 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,true,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03774 psf13_t03775

theorem psf13_t03778 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,true,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03776 psf13_t03777

theorem psf13_t03780 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,true,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03778 psf13_t03779

theorem psf13_t03782 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03780 psf13_t03781

theorem psf13_t03784 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03783 psf13_t03782

theorem psf13_t03786 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03785 psf13_t03784

theorem psf13_t03788 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03786 psf13_t03787

#print axioms psf13_t03785
#print axioms psf13_t03783_batch
#print axioms psf13_t03783
#print axioms psf13_t03760
#print axioms psf13_t03765
#print axioms psf13_t03775
#print axioms psf13_t03781
#print axioms psf13_t03779
#print axioms psf13_t03767
#print axioms psf13_t03758
#print axioms psf13_t03769
#print axioms psf13_t03771
#print axioms psf13_t03777
#print axioms psf13_t03750_batch
#print axioms psf13_t03750
#print axioms psf13_t03754
#print axioms psf13_t03787
#print axioms psf13_t03756_batch
#print axioms psf13_t03756
#print axioms psf13_t03762
#print axioms psf13_t03773
#print axioms psf13_t03747
#print axioms psf13_t03748
#print axioms psf13_t03749
#print axioms psf13_t03751
#print axioms psf13_t03752
#print axioms psf13_t03753
#print axioms psf13_t03755
#print axioms psf13_t03757
#print axioms psf13_t03759
#print axioms psf13_t03761
#print axioms psf13_t03763
#print axioms psf13_t03764
#print axioms psf13_t03766
#print axioms psf13_t03768
#print axioms psf13_t03770
#print axioms psf13_t03772
#print axioms psf13_t03774
#print axioms psf13_t03776
#print axioms psf13_t03778
#print axioms psf13_t03780
#print axioms psf13_t03782
#print axioms psf13_t03784
#print axioms psf13_t03786
#print axioms psf13_t03788

end FiveSeedForest
