import Santolina53M004

open scoped Nat BigOperators
namespace FiveSeedForest

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 6200

theorem psf13_t01116 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_nil false)
    decide +kernel

theorem psf13_t01092_batch : pytBlock (ppvVector false) (ppvMasks false) [] [false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,true,false,false,false,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,true,false,false,false,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,true,false,false,false,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,true,false,false,false,false,false,true,false,false,false,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t01092 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,true,false,false,false,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t01092_batch.1

theorem psf13_t01125 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,true,false,false,false,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t01092_batch.2.1

theorem psf13_t01118 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t01092_batch.2.2.1

theorem psf13_t01127 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,true,false,false,false,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t01092_batch.2.2.2.1

theorem psf13_t01103 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,true,false,false,false,false,false,true,false,false,false,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t01092_batch.2.2.2.2

theorem psf13_t01093_batch : pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,true,false,false,false,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [false,false,false,false,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,true,false,false,false,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,true,false,false,false,false,false,true,false,false,false,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,true,false,false,false,false,false,true,false,false,false,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t01093 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,true,false,false,false,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t01093_batch.1

theorem psf13_t01135 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t01093_batch.2.1

theorem psf13_t01131 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,false,false,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t01093_batch.2.2.1

theorem psf13_t01107 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,true,false,false,false,false,false,true,false,false,false,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t01093_batch.2.2.2.1

theorem psf13_t01109 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,false,false,false,false,false,true,false,false,false,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t01093_batch.2.2.2.2.1

theorem psf13_t01120 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t01093_batch.2.2.2.2.2

theorem psf13_t01115_batch : pytBlock (ppvVector false) (ppvMasks false) [] [false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,false,false,false,true,false,false,false,false,false,true,false,false,false,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,true,false,false,false,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,false,true,false,false,false,false,false,true,false,false,false,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,true,false,false,false,false,false,true,false,false,false,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,true,false,false,false,false,false,true,false,false,false,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,false,false,false,false,false,true,false,false,false,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,false,true,false,false,false,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,true,false,false,false,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,false,false,false,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t01115 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t01115_batch.1

theorem psf13_t01141 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t01115_batch.2.1

theorem psf13_t01097 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,false,true,false,false,false,false,false,true,false,false,false,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t01115_batch.2.2.1

theorem psf13_t01095 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,true,false,false,false,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t01115_batch.2.2.2.1

theorem psf13_t01101 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,true,false,false,false,false,false,true,false,false,false,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t01115_batch.2.2.2.2.1

theorem psf13_t01105 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,true,false,false,false,false,false,true,false,false,false,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t01115_batch.2.2.2.2.2.1

theorem psf13_t01111 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,false,false,false,false,true,false,false,false,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t01115_batch.2.2.2.2.2.2.1

theorem psf13_t01113 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,false,false,false,true,false,false,false,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t01115_batch.2.2.2.2.2.2.2.1

theorem psf13_t01122 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,true,false,false,false,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t01115_batch.2.2.2.2.2.2.2.2.1

theorem psf13_t01129 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,false,false,false,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t01115_batch.2.2.2.2.2.2.2.2.2.1

theorem psf13_t01133 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,false,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t01115_batch.2.2.2.2.2.2.2.2.2.2.1

theorem psf13_t01138 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t01115_batch.2.2.2.2.2.2.2.2.2.2.2

theorem psf13_t01099_batch : pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,false,false,true,false,false,false,false,false,true,false,false,false,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t01099 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,true,false,false,false,false,false,true,false,false,false,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t01099_batch.1

theorem psf13_t01143 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t01099_batch.2.1

theorem psf13_t01145 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t01099_batch.2.2.1

theorem psf13_t01147 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t01099_batch.2.2.2

theorem psf13_t01094 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,true,false,false,false,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01092 psf13_t01093

theorem psf13_t01096 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,true,false,false,false,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01094 psf13_t01095

theorem psf13_t01098 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,true,false,false,false,false,false,true,false,false,false,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01096 psf13_t01097

theorem psf13_t01100 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,true,false,false,false,false,false,true,false,false,false,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01098 psf13_t01099

theorem psf13_t01102 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,true,false,false,false,false,false,true,false,false,false,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01100 psf13_t01101

theorem psf13_t01104 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,true,false,false,false,false,false,true,false,false,false,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01102 psf13_t01103

theorem psf13_t01106 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,true,false,false,false,false,false,true,false,false,false,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01104 psf13_t01105

theorem psf13_t01108 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,false,false,false,false,false,true,false,false,false,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01106 psf13_t01107

theorem psf13_t01110 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,false,false,false,false,true,false,false,false,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01108 psf13_t01109

theorem psf13_t01112 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,false,false,false,true,false,false,false,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01110 psf13_t01111

theorem psf13_t01114 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,true,false,false,false,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01112 psf13_t01113

theorem psf13_t01117 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01115 psf13_t01116

theorem psf13_t01119 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01117 psf13_t01118

theorem psf13_t01121 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01119 psf13_t01120

theorem psf13_t01123 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,true,false,false,false,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01121 psf13_t01122

theorem psf13_t01124 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,true,false,false,false,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01123 psf13_t01114

theorem psf13_t01126 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,true,false,false,false,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01124 psf13_t01125

theorem psf13_t01128 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,false,false,false,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01126 psf13_t01127

theorem psf13_t01130 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,false,false,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01128 psf13_t01129

theorem psf13_t01132 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,false,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01130 psf13_t01131

theorem psf13_t01134 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01132 psf13_t01133

theorem psf13_t01136 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01135 psf13_t01134

theorem psf13_t01137 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01136 psf13_t01091

theorem psf13_t01139 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01137 psf13_t01138

theorem psf13_t01140 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01139 psf13_t01049

theorem psf13_t01142 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01140 psf13_t01141

theorem psf13_t01144 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01142 psf13_t01143

theorem psf13_t01146 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01144 psf13_t01145

theorem psf13_t01148 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01146 psf13_t01147

def psf13_k01149 : PnxKey :=
  (5,46094,17,12005627180552587913972623477128621279906066385063641088,12005458734826180879387411441302599928918188399040093383,[46093, 9157, 8053, 6793, 5323, 4663, 4621, 4597, 3001, 1933, 1291, 1153, 373, 73])

theorem psf13_t01149 : pnxDone false psf13_k01149 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k01150 : PnxKey :=
  (5,42194,17,182611541976047867984946899367360581636861029725427990528,182609346019198224954892731922971125234597707753820367773,[42193, 9157, 8053, 6793, 5323, 4663, 4621, 4597, 3001, 1933, 1291, 1213, 1153, 373])

theorem psf13_t01150 : pnxDone false psf13_k01150 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k01151 : PnxKey :=
  (5,57038,17,948449436768565029706944586015257677448588664954062635008,948431240051268289471605503862905394384536883524167377257,[57037, 9241, 8053, 6793, 5323, 4663, 4597, 3001, 1933, 1291, 1213, 1153, 373, 241, 73])

theorem psf13_t01151 : pnxDone false psf13_k01151 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

#print axioms psf13_t01116
#print axioms psf13_t01092_batch
#print axioms psf13_t01092
#print axioms psf13_t01125
#print axioms psf13_t01118
#print axioms psf13_t01127
#print axioms psf13_t01103
#print axioms psf13_t01093_batch
#print axioms psf13_t01093
#print axioms psf13_t01135
#print axioms psf13_t01131
#print axioms psf13_t01107
#print axioms psf13_t01109
#print axioms psf13_t01120
#print axioms psf13_t01115_batch
#print axioms psf13_t01115
#print axioms psf13_t01141
#print axioms psf13_t01097
#print axioms psf13_t01095
#print axioms psf13_t01101
#print axioms psf13_t01105
#print axioms psf13_t01111
#print axioms psf13_t01113
#print axioms psf13_t01122
#print axioms psf13_t01129
#print axioms psf13_t01133
#print axioms psf13_t01138
#print axioms psf13_t01099_batch
#print axioms psf13_t01099
#print axioms psf13_t01143
#print axioms psf13_t01145
#print axioms psf13_t01147
#print axioms psf13_t01094
#print axioms psf13_t01096
#print axioms psf13_t01098
#print axioms psf13_t01100
#print axioms psf13_t01102
#print axioms psf13_t01104
#print axioms psf13_t01106
#print axioms psf13_t01108
#print axioms psf13_t01110
#print axioms psf13_t01112
#print axioms psf13_t01114
#print axioms psf13_t01117
#print axioms psf13_t01119
#print axioms psf13_t01121
#print axioms psf13_t01123
#print axioms psf13_t01124
#print axioms psf13_t01126
#print axioms psf13_t01128
#print axioms psf13_t01130
#print axioms psf13_t01132
#print axioms psf13_t01134
#print axioms psf13_t01136
#print axioms psf13_t01137
#print axioms psf13_t01139
#print axioms psf13_t01140
#print axioms psf13_t01142
#print axioms psf13_t01144
#print axioms psf13_t01146
#print axioms psf13_t01148
#print axioms psf13_t01149
#print axioms psf13_t01150
#print axioms psf13_t01151

end FiveSeedForest
