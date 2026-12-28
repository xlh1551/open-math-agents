import Poppy53Complete

open scoped Nat BigOperators
namespace FiveSeedForest

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 6200

theorem psf13_t02782 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  by
    apply prm_block (pnx_nil false)
    decide +kernel

theorem psf13_t02776_batch : prmBlock (ppvVector false) (ppvMasks false) [] [false,false,false,true,false,false,false,true,false,false,true,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,true,false,false,true,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,true,false,false,false,true,false,false,true,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,true,false,false,true,false,false,false,true,false,false,true,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,false,false,true,false,false,true,false,true,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,false,true,false,false,true,false,true,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,true,false,false,true,false,true,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,true,false,false,true,false,false,false,true,false,false,true,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,true,false,false,true,false,false,false,true,false,false,true,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,false,false,true,false,false,true,false,false,false,true,false,false,true,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t02776 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,false,false,false,true,false,false,true,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02776_batch.1

theorem psf13_t02795 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,true,false,false,true,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02776_batch.2.1

theorem psf13_t02780 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,false,true,false,false,true,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02776_batch.2.2.1

theorem psf13_t02768 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,true,false,false,true,false,false,false,true,false,false,true,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02776_batch.2.2.2.1

theorem psf13_t02819 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,false,false,true,false,true,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02776_batch.2.2.2.2.1

theorem psf13_t02821 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,false,true,false,true,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02776_batch.2.2.2.2.2.1

theorem psf13_t02823 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,true,false,true,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02776_batch.2.2.2.2.2.2.1

theorem psf13_t02764 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,true,false,false,true,false,false,false,true,false,false,true,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02776_batch.2.2.2.2.2.2.2.1

theorem psf13_t02766 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,true,false,false,true,false,false,false,true,false,false,true,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02776_batch.2.2.2.2.2.2.2.2.1

theorem psf13_t02770 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,false,false,true,false,false,false,true,false,false,true,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02776_batch.2.2.2.2.2.2.2.2.2

theorem psf13_t02811_batch : prmBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,false,true,false,false,true,false,true,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,false,false,true,false,false,true,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,false,true,false,false,true,false,false,false,true,false,false,true,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t02811 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,true,false,false,true,false,true,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02811_batch.1

theorem psf13_t02798 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,false,false,true,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02811_batch.2.1

theorem psf13_t02772 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,false,true,false,false,false,true,false,false,true,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02811_batch.2.2

theorem psf13_t02761_batch : prmBlock (ppvVector false) (ppvMasks false) [] [false,false,false,false,false,false,false,true,false,false,true,false,false,false,true,false,false,true,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,true,false,false,true,false,true,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,true,false,false,true,false,false,false,true,false,false,true,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,false,true,false,false,false,true,false,false,true,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,false,false,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,false,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,true,false,false,true,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,true,false,false,true,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,false,true,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,true,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t02761 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,true,false,false,true,false,false,false,true,false,false,true,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02761_batch.1

theorem psf13_t02783 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02761_batch.2.1

theorem psf13_t02817 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,true,false,false,true,false,true,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02761_batch.2.2.1

theorem psf13_t02774 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,true,false,false,false,true,false,false,true,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02761_batch.2.2.2.1

theorem psf13_t02778 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,false,false,true,false,false,true,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02761_batch.2.2.2.2.1

theorem psf13_t02785 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02761_batch.2.2.2.2.2.1

theorem psf13_t02787 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02761_batch.2.2.2.2.2.2.1

theorem psf13_t02789 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02761_batch.2.2.2.2.2.2.2.1

theorem psf13_t02793 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,true,false,false,true,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02761_batch.2.2.2.2.2.2.2.2.1

theorem psf13_t02802 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,true,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02761_batch.2.2.2.2.2.2.2.2.2.1

theorem psf13_t02806 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02761_batch.2.2.2.2.2.2.2.2.2.2.1

theorem psf13_t02808 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02761_batch.2.2.2.2.2.2.2.2.2.2.2

theorem psf13_t02800_batch : prmBlock (ppvVector false) (ppvMasks false) [] [true,false,true,false,false,true,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,true,false,false,true,false,true,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,true,false,false,true,false,true,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t02800 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,false,true,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02800_batch.1

theorem psf13_t02813 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,true,false,false,true,false,true,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02800_batch.2.1

theorem psf13_t02815 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,true,false,false,true,false,true,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02800_batch.2.2

theorem psf13_t02810_batch : prmBlock (ppvVector false) (ppvMasks false) [] [false,false,false,false,false,false,false,true,false,false,true,false,true,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,false,true,false,false,true,false,false,false,true,false,false,true,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t02810 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,true,false,false,true,false,true,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02810_batch.1

theorem psf13_t02762 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,true,false,false,true,false,false,false,true,false,false,true,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02810_batch.2

theorem psf13_t02804_batch : prmBlock (ppvVector false) (ppvMasks false) [] [false,false,false,true,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [false,false,false,false,false,false,false,true,false,false,true,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t02804 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02804_batch.1

theorem psf13_t02791 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,true,false,false,true,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02804_batch.2

theorem psf13_t02763 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,true,false,false,true,false,false,false,true,false,false,true,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02761 psf13_t02762

theorem psf13_t02765 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,true,false,false,true,false,false,false,true,false,false,true,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02763 psf13_t02764

theorem psf13_t02767 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,true,false,false,true,false,false,false,true,false,false,true,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02765 psf13_t02766

theorem psf13_t02769 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,false,false,true,false,false,false,true,false,false,true,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02767 psf13_t02768

theorem psf13_t02771 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,false,true,false,false,false,true,false,false,true,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02769 psf13_t02770

theorem psf13_t02773 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,true,false,false,false,true,false,false,true,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02771 psf13_t02772

theorem psf13_t02775 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,false,false,false,true,false,false,true,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02773 psf13_t02774

theorem psf13_t02777 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,false,false,true,false,false,true,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02776 psf13_t02775

theorem psf13_t02779 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,false,true,false,false,true,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02777 psf13_t02778

theorem psf13_t02781 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,true,false,false,true,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02779 psf13_t02780

theorem psf13_t02784 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02782 psf13_t02783

theorem psf13_t02786 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02784 psf13_t02785

theorem psf13_t02788 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02786 psf13_t02787

theorem psf13_t02790 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02788 psf13_t02789

theorem psf13_t02792 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,true,false,false,true,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02791 psf13_t02790

theorem psf13_t02794 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,true,false,false,true,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02792 psf13_t02793

theorem psf13_t02796 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,true,false,false,true,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02794 psf13_t02795

theorem psf13_t02797 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,false,false,true,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02796 psf13_t02781

theorem psf13_t02799 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,false,true,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02797 psf13_t02798

theorem psf13_t02801 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,true,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02799 psf13_t02800

theorem psf13_t02803 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02801 psf13_t02802

theorem psf13_t02805 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02804 psf13_t02803

theorem psf13_t02807 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02805 psf13_t02806

theorem psf13_t02809 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02807 psf13_t02808

theorem psf13_t02812 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,true,false,false,true,false,true,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02810 psf13_t02811

theorem psf13_t02814 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,true,false,false,true,false,true,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02812 psf13_t02813

theorem psf13_t02816 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,true,false,false,true,false,true,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02814 psf13_t02815

theorem psf13_t02818 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,false,false,true,false,true,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02816 psf13_t02817

theorem psf13_t02820 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,false,true,false,true,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02818 psf13_t02819

theorem psf13_t02822 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,true,false,true,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02820 psf13_t02821

theorem psf13_t02824 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,false,true,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02822 psf13_t02823

#print axioms psf13_t02782
#print axioms psf13_t02776_batch
#print axioms psf13_t02776
#print axioms psf13_t02795
#print axioms psf13_t02780
#print axioms psf13_t02768
#print axioms psf13_t02819
#print axioms psf13_t02821
#print axioms psf13_t02823
#print axioms psf13_t02764
#print axioms psf13_t02766
#print axioms psf13_t02770
#print axioms psf13_t02811_batch
#print axioms psf13_t02811
#print axioms psf13_t02798
#print axioms psf13_t02772
#print axioms psf13_t02761_batch
#print axioms psf13_t02761
#print axioms psf13_t02783
#print axioms psf13_t02817
#print axioms psf13_t02774
#print axioms psf13_t02778
#print axioms psf13_t02785
#print axioms psf13_t02787
#print axioms psf13_t02789
#print axioms psf13_t02793
#print axioms psf13_t02802
#print axioms psf13_t02806
#print axioms psf13_t02808
#print axioms psf13_t02800_batch
#print axioms psf13_t02800
#print axioms psf13_t02813
#print axioms psf13_t02815
#print axioms psf13_t02810_batch
#print axioms psf13_t02810
#print axioms psf13_t02762
#print axioms psf13_t02804_batch
#print axioms psf13_t02804
#print axioms psf13_t02791
#print axioms psf13_t02763
#print axioms psf13_t02765
#print axioms psf13_t02767
#print axioms psf13_t02769
#print axioms psf13_t02771
#print axioms psf13_t02773
#print axioms psf13_t02775
#print axioms psf13_t02777
#print axioms psf13_t02779
#print axioms psf13_t02781
#print axioms psf13_t02784
#print axioms psf13_t02786
#print axioms psf13_t02788
#print axioms psf13_t02790
#print axioms psf13_t02792
#print axioms psf13_t02794
#print axioms psf13_t02796
#print axioms psf13_t02797
#print axioms psf13_t02799
#print axioms psf13_t02801
#print axioms psf13_t02803
#print axioms psf13_t02805
#print axioms psf13_t02807
#print axioms psf13_t02809
#print axioms psf13_t02812
#print axioms psf13_t02814
#print axioms psf13_t02816
#print axioms psf13_t02818
#print axioms psf13_t02820
#print axioms psf13_t02822
#print axioms psf13_t02824

end FiveSeedForest
