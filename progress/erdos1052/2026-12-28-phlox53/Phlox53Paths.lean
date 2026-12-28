import Phlox53Pilot

open scoped Nat BigOperators
namespace FiveSeedForest

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 6200

theorem psf13_t02751_batch : phxBlock (ppvVector false) (ppvMasks false) [] [false,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    phxBlock (ppvVector false) (ppvMasks false) [] [false,false,true,false,true,true,true,true,true,true,true] = true ∧
    phxBlock (ppvVector false) (ppvMasks false) [] [false,true,true,true,false,true,true,true,true,true,true] = true ∧
    phxBlock (ppvVector false) (ppvMasks false) [] [false,true,false,true,true,true,true,true,true] = true ∧
    phxBlock (ppvVector false) (ppvMasks false) [] [false,false,true,true,true,true,true,true] = true ∧
    phxBlock (ppvVector false) (ppvMasks false) [] [false,false,true,true,true,true,true,true,true] = true ∧
    phxBlock (ppvVector false) (ppvMasks false) [] [false,false,true,true,false,true,true,true,true,true,true] = true ∧
    phxBlock (ppvVector false) (ppvMasks false) [] [false,true,true,true,true,true] = true ∧
    phxBlock (ppvVector false) (ppvMasks false) [] [false,true,true,true,true] = true ∧
    phxBlock (ppvVector false) (ppvMasks false) [] [false,true,true,true] = true ∧
    phxBlock (ppvVector false) (ppvMasks false) [] [false,true,true] = true ∧
    phxBlock (ppvVector false) (ppvMasks false) [] [false,true] = true :=
  by decide +kernel

theorem psf13_t02751 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,true,false,true,true,true,true,true,true,true] = true :=
  phx_block (pnx_nil false) psf13_t02751_batch.1

theorem psf13_t02753 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,true,true,true,true,true,true,true] = true :=
  phx_block (pnx_nil false) psf13_t02751_batch.2.1

theorem psf13_t03024 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,true,true,false,true,true,true,true,true,true] = true :=
  phx_block (pnx_nil false) psf13_t02751_batch.2.2.1

theorem psf13_t04010 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,true,true,true,true,true,true] = true :=
  phx_block (pnx_nil false) psf13_t02751_batch.2.2.2.1

theorem psf13_t04012 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,true,true,true,true,true] = true :=
  phx_block (pnx_nil false) psf13_t02751_batch.2.2.2.2.1

theorem psf13_t02757 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,true,true,true,true,true,true] = true :=
  phx_block (pnx_nil false) psf13_t02751_batch.2.2.2.2.2.1

theorem psf13_t04007 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,true,false,true,true,true,true,true,true] = true :=
  phx_block (pnx_nil false) psf13_t02751_batch.2.2.2.2.2.2.1

theorem psf13_t04015 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,true,true,true,true] = true :=
  phx_block (pnx_nil false) psf13_t02751_batch.2.2.2.2.2.2.2.1

theorem psf13_t04017 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,true,true,true] = true :=
  phx_block (pnx_nil false) psf13_t02751_batch.2.2.2.2.2.2.2.2.1

theorem psf13_t04019 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,true,true] = true :=
  phx_block (pnx_nil false) psf13_t02751_batch.2.2.2.2.2.2.2.2.2.1

theorem psf13_t04021 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,true] = true :=
  phx_block (pnx_nil false) psf13_t02751_batch.2.2.2.2.2.2.2.2.2.2.1

theorem psf13_t04023 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true] = true :=
  phx_block (pnx_nil false) psf13_t02751_batch.2.2.2.2.2.2.2.2.2.2.2

theorem psf13_t04025_batch : phxBlock (ppvVector false) (ppvMasks false) [] [false] = true ∧
    phxBlock (ppvVector false) (ppvMasks false) [] [true,true,false,true,true,true,true,true,true,true] = true ∧
    phxBlock (ppvVector false) (ppvMasks false) [] [true,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    phxBlock (ppvVector false) (ppvMasks false) [] [true,true,true,true,true,true,true,true] = true ∧
    phxBlock (ppvVector false) (ppvMasks false) [] [true,true,true,true,true,false,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t04025 : pnxPiece false (ppvVector false) (ppvMasks false) [false] = true :=
  phx_block (pnx_nil false) psf13_t04025_batch.1

theorem psf13_t02755 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,true,true,true,true,true,true,true] = true :=
  phx_block (pnx_nil false) psf13_t04025_batch.2.1

theorem psf13_t04005 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,true,true,false,true,true,true,true,true,true] = true :=
  phx_block (pnx_nil false) psf13_t04025_batch.2.2.1

theorem psf13_t02759 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,true,true,true,true,true,true] = true :=
  phx_block (pnx_nil false) psf13_t04025_batch.2.2.2.1

theorem psf13_t03022 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,true,true,true,false,true,true,true,true,true,true] = true :=
  phx_block (pnx_nil false) psf13_t04025_batch.2.2.2.2

#print axioms psf13_t02751_batch
#print axioms psf13_t02751
#print axioms psf13_t02753
#print axioms psf13_t03024
#print axioms psf13_t04010
#print axioms psf13_t04012
#print axioms psf13_t02757
#print axioms psf13_t04007
#print axioms psf13_t04015
#print axioms psf13_t04017
#print axioms psf13_t04019
#print axioms psf13_t04021
#print axioms psf13_t04023
#print axioms psf13_t04025_batch
#print axioms psf13_t04025
#print axioms psf13_t02755
#print axioms psf13_t04005
#print axioms psf13_t02759
#print axioms psf13_t03022

end FiveSeedForest
