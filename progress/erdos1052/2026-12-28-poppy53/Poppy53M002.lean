import Poppy53M001

open scoped Nat BigOperators
namespace FiveSeedForest

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 6200

theorem psf13_t00190_batch : prmBlock (ppvVector false) (ppvMasks false) [] [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,true,false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,true,false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,true,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t00190 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,true,false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t00190_batch.1

theorem psf13_t00193 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,true,false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t00190_batch.2.1

theorem psf13_t00141 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,true,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t00190_batch.2.2.1

theorem psf13_t00125 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t00190_batch.2.2.2.1

theorem psf13_t00127 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t00190_batch.2.2.2.2.1

theorem psf13_t00131 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t00190_batch.2.2.2.2.2.1

theorem psf13_t00154 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t00190_batch.2.2.2.2.2.2.1

theorem psf13_t00158 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t00190_batch.2.2.2.2.2.2.2

theorem psf13_t00152_batch : prmBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,false,false,false,false,false,false,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,false,false,false,false,false,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,false,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t00152 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t00152_batch.1

theorem psf13_t00123 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t00152_batch.2.1

theorem psf13_t00162 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,false,false,false,false,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t00152_batch.2.2.1

theorem psf13_t00164 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,false,false,false,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t00152_batch.2.2.2.1

theorem psf13_t00172 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t00152_batch.2.2.2.2

theorem psf13_t00174_batch : prmBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,false,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,false,false,true,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,false,true,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,true,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t00174 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t00174_batch.1

theorem psf13_t00178 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t00174_batch.2.1

theorem psf13_t00180 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t00174_batch.2.2.1

theorem psf13_t00182 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t00174_batch.2.2.2.1

theorem psf13_t00184 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t00174_batch.2.2.2.2.1

theorem psf13_t00129 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t00174_batch.2.2.2.2.2.1

theorem psf13_t00133 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t00174_batch.2.2.2.2.2.2.1

theorem psf13_t00137 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t00174_batch.2.2.2.2.2.2.2.1

theorem psf13_t00143 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t00174_batch.2.2.2.2.2.2.2.2.1

theorem psf13_t00145 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t00174_batch.2.2.2.2.2.2.2.2.2.1

theorem psf13_t00147 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t00174_batch.2.2.2.2.2.2.2.2.2.2.1

theorem psf13_t00156 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t00174_batch.2.2.2.2.2.2.2.2.2.2.2

theorem psf13_t00160_batch : prmBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,false,false,false,false,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,false,false,false,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,false,false,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t00160 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t00160_batch.1

theorem psf13_t00166 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,false,false,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t00160_batch.2.1

theorem psf13_t00168 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,false,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t00160_batch.2.2.1

theorem psf13_t00170 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t00160_batch.2.2.2.1

theorem psf13_t00176 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t00160_batch.2.2.2.2.1

theorem psf13_t00186 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t00160_batch.2.2.2.2.2

theorem psf13_t00124 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00123 psf13_t00122

theorem psf13_t00126 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00124 psf13_t00125

theorem psf13_t00128 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00126 psf13_t00127

theorem psf13_t00130 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00128 psf13_t00129

theorem psf13_t00132 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00130 psf13_t00131

theorem psf13_t00134 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00132 psf13_t00133

theorem psf13_t00135 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00134 psf13_t00113

theorem psf13_t00136 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00135 psf13_t00077

theorem psf13_t00138 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00136 psf13_t00137

theorem psf13_t00140 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,true,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00138 psf13_t00139

theorem psf13_t00142 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00140 psf13_t00141

theorem psf13_t00144 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00142 psf13_t00143

theorem psf13_t00146 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00144 psf13_t00145

theorem psf13_t00148 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00146 psf13_t00147

def psf13_k00149 : PnxKey :=
  (4,73454,16,2509144678418683345443793303189954365208162642347589369856,2509140875578671803791968991232243385143901375399379517047,[73453, 22153, 8053, 6793, 5323, 4621, 4597, 3343, 3001, 1291, 1213, 1153, 373, 241, 73])

theorem psf13_t00149 : pnxDone false psf13_k00149 = true :=
  by
    apply prm_done (pnx_nil false)
    decide +kernel

def psf13_k00150 : PnxKey :=
  (5,22154,17,132062044120275956237127209373781378240436153394902597632,132060046083087989673261525854328599218100072389441027213,[22153, 8053, 6793, 5323, 4621, 4597, 3343, 3001, 1933, 1291, 1213, 1153, 373, 241, 73])

theorem psf13_t00150 : pnxDone false psf13_k00150 = true :=
  by
    apply prm_done (pnx_cons psf13_t00149 (pnx_nil false))
    decide +kernel

theorem psf13_t00151 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by
    apply prm_block (pnx_cons psf13_t00150 (pnx_nil false))
    decide +kernel

theorem psf13_t00153 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00151 psf13_t00152

theorem psf13_t00155 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00153 psf13_t00154

theorem psf13_t00157 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00155 psf13_t00156

theorem psf13_t00159 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00157 psf13_t00158

theorem psf13_t00161 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00159 psf13_t00160

theorem psf13_t00163 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,false,false,false,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00161 psf13_t00162

theorem psf13_t00165 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,false,false,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00163 psf13_t00164

theorem psf13_t00167 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,false,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00165 psf13_t00166

theorem psf13_t00169 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00167 psf13_t00168

theorem psf13_t00171 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00169 psf13_t00170

theorem psf13_t00173 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00171 psf13_t00172

theorem psf13_t00175 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00173 psf13_t00174

theorem psf13_t00177 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00175 psf13_t00176

theorem psf13_t00179 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00177 psf13_t00178

theorem psf13_t00181 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00179 psf13_t00180

theorem psf13_t00183 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00181 psf13_t00182

theorem psf13_t00185 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00183 psf13_t00184

theorem psf13_t00187 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00185 psf13_t00186

def psf13_k00188 : PnxKey :=
  (5,237158,16,510345720603382660358395949913118422476701669470807756111872,510345481792870195234730516314456583819860516626900555320611,[237157, 14173, 9157, 6793, 5323, 4621, 4597, 4027, 3343, 3001, 1933, 1291, 1213, 1153, 73])

theorem psf13_t00188 : pnxDone false psf13_k00188 = true :=
  by
    apply prm_done (pnx_nil false)
    decide +kernel

def psf13_k00189 : PnxKey :=
  (5,49058,16,4303844773263354791941386012327380050992979367772028928,4303843697390517673742656931787724502819727916637014609,[49057, 18313, 6793, 5323, 4621, 4597, 4027, 3343, 3001, 1933, 1213, 1153, 373, 73])

theorem psf13_t00189 : pnxDone false psf13_k00189 = true :=
  by
    apply prm_done (pnx_nil false)
    decide +kernel

theorem psf13_t00191 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,true,false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by
    apply prm_block (pnx_cons psf13_t00189 (pnx_nil false))
    decide +kernel

theorem psf13_t00192 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,true,false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00190 psf13_t00191

theorem psf13_t00194 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,true,false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00192 psf13_t00193

#print axioms psf13_t00190_batch
#print axioms psf13_t00190
#print axioms psf13_t00193
#print axioms psf13_t00141
#print axioms psf13_t00125
#print axioms psf13_t00127
#print axioms psf13_t00131
#print axioms psf13_t00154
#print axioms psf13_t00158
#print axioms psf13_t00152_batch
#print axioms psf13_t00152
#print axioms psf13_t00123
#print axioms psf13_t00162
#print axioms psf13_t00164
#print axioms psf13_t00172
#print axioms psf13_t00174_batch
#print axioms psf13_t00174
#print axioms psf13_t00178
#print axioms psf13_t00180
#print axioms psf13_t00182
#print axioms psf13_t00184
#print axioms psf13_t00129
#print axioms psf13_t00133
#print axioms psf13_t00137
#print axioms psf13_t00143
#print axioms psf13_t00145
#print axioms psf13_t00147
#print axioms psf13_t00156
#print axioms psf13_t00160_batch
#print axioms psf13_t00160
#print axioms psf13_t00166
#print axioms psf13_t00168
#print axioms psf13_t00170
#print axioms psf13_t00176
#print axioms psf13_t00186
#print axioms psf13_t00124
#print axioms psf13_t00126
#print axioms psf13_t00128
#print axioms psf13_t00130
#print axioms psf13_t00132
#print axioms psf13_t00134
#print axioms psf13_t00135
#print axioms psf13_t00136
#print axioms psf13_t00138
#print axioms psf13_t00140
#print axioms psf13_t00142
#print axioms psf13_t00144
#print axioms psf13_t00146
#print axioms psf13_t00148
#print axioms psf13_t00149
#print axioms psf13_t00150
#print axioms psf13_t00151
#print axioms psf13_t00153
#print axioms psf13_t00155
#print axioms psf13_t00157
#print axioms psf13_t00159
#print axioms psf13_t00161
#print axioms psf13_t00163
#print axioms psf13_t00165
#print axioms psf13_t00167
#print axioms psf13_t00169
#print axioms psf13_t00171
#print axioms psf13_t00173
#print axioms psf13_t00175
#print axioms psf13_t00177
#print axioms psf13_t00179
#print axioms psf13_t00181
#print axioms psf13_t00183
#print axioms psf13_t00185
#print axioms psf13_t00187
#print axioms psf13_t00188
#print axioms psf13_t00189
#print axioms psf13_t00191
#print axioms psf13_t00192
#print axioms psf13_t00194

end FiveSeedForest
