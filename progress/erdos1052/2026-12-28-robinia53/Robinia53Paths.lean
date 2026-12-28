import Robinia53M006

open scoped Nat BigOperators
namespace FiveSeedForest

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 6200

theorem psf13_t03861 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,false,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_nil false)
    decide +kernel

theorem psf13_t03826 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,true,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_nil false)
    decide +kernel

theorem psf13_t03834_batch : pytBlock (ppvVector false) (ppvMasks false) [] [false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [false,false,false,false,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t03834 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03834_batch.1

theorem psf13_t03864 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03834_batch.2.1

theorem psf13_t03838 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03834_batch.2.2

theorem psf13_t03862_batch : pytBlock (ppvVector false) (ppvMasks false) [] [true,true,false,false,false,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [false,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,true,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,true,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t03862 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,false,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03862_batch.1

theorem psf13_t03848 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03862_batch.2.1

theorem psf13_t03828 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03862_batch.2.2.1

theorem psf13_t03842 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03862_batch.2.2.2.1

theorem psf13_t03873 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03862_batch.2.2.2.2.1

theorem psf13_t03830 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03862_batch.2.2.2.2.2.1

theorem psf13_t03840 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03862_batch.2.2.2.2.2.2.1

theorem psf13_t03844 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03862_batch.2.2.2.2.2.2.2.1

theorem psf13_t03850 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03862_batch.2.2.2.2.2.2.2.2.1

theorem psf13_t03855 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03862_batch.2.2.2.2.2.2.2.2.2.1

theorem psf13_t03857 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03862_batch.2.2.2.2.2.2.2.2.2.2.1

theorem psf13_t03859 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03862_batch.2.2.2.2.2.2.2.2.2.2.2

theorem psf13_t03852_batch : pytBlock (ppvVector false) (ppvMasks false) [] [false,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [false,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t03852 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03852_batch.1

theorem psf13_t03846 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03852_batch.2.1

theorem psf13_t03866 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03852_batch.2.2.1

theorem psf13_t03868 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03852_batch.2.2.2.1

theorem psf13_t03871 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03852_batch.2.2.2.2.1

theorem psf13_t03832 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03852_batch.2.2.2.2.2

theorem psf13_t03836 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_nil false)
    decide +kernel

theorem psf13_t03827 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03825 psf13_t03826

theorem psf13_t03829 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03827 psf13_t03828

theorem psf13_t03831 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03829 psf13_t03830

theorem psf13_t03833 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03831 psf13_t03832

theorem psf13_t03835 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03834 psf13_t03833

theorem psf13_t03837 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03835 psf13_t03836

theorem psf13_t03839 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03837 psf13_t03838

theorem psf13_t03841 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03839 psf13_t03840

theorem psf13_t03843 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03841 psf13_t03842

theorem psf13_t03845 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03843 psf13_t03844

theorem psf13_t03847 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03846 psf13_t03845

theorem psf13_t03849 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03848 psf13_t03847

theorem psf13_t03851 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03849 psf13_t03850

theorem psf13_t03853 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03852 psf13_t03851

theorem psf13_t03854 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03853 psf13_t03824

theorem psf13_t03856 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03854 psf13_t03855

theorem psf13_t03858 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03856 psf13_t03857

theorem psf13_t03860 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03858 psf13_t03859

theorem psf13_t03863 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03861 psf13_t03862

theorem psf13_t03865 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03864 psf13_t03863

theorem psf13_t03867 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03865 psf13_t03866

theorem psf13_t03869 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03867 psf13_t03868

theorem psf13_t03870 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03869 psf13_t03860

theorem psf13_t03872 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03870 psf13_t03871

theorem psf13_t03874 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03872 psf13_t03873

#print axioms psf13_t03861
#print axioms psf13_t03826
#print axioms psf13_t03834_batch
#print axioms psf13_t03834
#print axioms psf13_t03864
#print axioms psf13_t03838
#print axioms psf13_t03862_batch
#print axioms psf13_t03862
#print axioms psf13_t03848
#print axioms psf13_t03828
#print axioms psf13_t03842
#print axioms psf13_t03873
#print axioms psf13_t03830
#print axioms psf13_t03840
#print axioms psf13_t03844
#print axioms psf13_t03850
#print axioms psf13_t03855
#print axioms psf13_t03857
#print axioms psf13_t03859
#print axioms psf13_t03852_batch
#print axioms psf13_t03852
#print axioms psf13_t03846
#print axioms psf13_t03866
#print axioms psf13_t03868
#print axioms psf13_t03871
#print axioms psf13_t03832
#print axioms psf13_t03836
#print axioms psf13_t03827
#print axioms psf13_t03829
#print axioms psf13_t03831
#print axioms psf13_t03833
#print axioms psf13_t03835
#print axioms psf13_t03837
#print axioms psf13_t03839
#print axioms psf13_t03841
#print axioms psf13_t03843
#print axioms psf13_t03845
#print axioms psf13_t03847
#print axioms psf13_t03849
#print axioms psf13_t03851
#print axioms psf13_t03853
#print axioms psf13_t03854
#print axioms psf13_t03856
#print axioms psf13_t03858
#print axioms psf13_t03860
#print axioms psf13_t03863
#print axioms psf13_t03865
#print axioms psf13_t03867
#print axioms psf13_t03869
#print axioms psf13_t03870
#print axioms psf13_t03872
#print axioms psf13_t03874

end FiveSeedForest
