import Phlox53Search

open scoped Nat BigOperators
namespace FiveSeedForest

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 6200

theorem psf13_t00016_batch : phxBlock (ppvVector false) (ppvMasks false) [] [false,false,true,false,false,false,false,false,false,false,false,false,true,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    phxBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,false,false,false,true,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    phxBlock (ppvVector false) (ppvMasks false) [] [true,false,false,true,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    phxBlock (ppvVector false) (ppvMasks false) [] [true,false,false,true,false,false,false,false,true,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t00016 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,false,false,false,false,false,false,false,false,true,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  phx_block (pnx_nil false) psf13_t00016_batch.1

theorem psf13_t00023 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,false,true,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  phx_block (pnx_nil false) psf13_t00016_batch.2.1

theorem psf13_t00033 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  phx_block (pnx_nil false) psf13_t00016_batch.2.2.1

theorem psf13_t00005 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,false,false,false,false,true,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  phx_block (pnx_nil false) psf13_t00016_batch.2.2.2

theorem psf13_t00011_batch : phxBlock (ppvVector false) (ppvMasks false) [] [false,false,true,false,false,false,false,false,false,false,true,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    phxBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,true,false,false,false,false,true,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    phxBlock (ppvVector false) (ppvMasks false) [] [true,true,false,false,false,false,false,false,false,true,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    phxBlock (ppvVector false) (ppvMasks false) [] [true,true,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    phxBlock (ppvVector false) (ppvMasks false) [] [true,false,true,false,false,false,false,true,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t00011 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,false,false,false,false,false,false,true,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  phx_block (pnx_nil false) psf13_t00011_batch.1

theorem psf13_t00003 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,true,false,false,false,false,true,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  phx_block (pnx_nil false) psf13_t00011_batch.2.1

theorem psf13_t00014 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,false,false,false,false,false,true,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  phx_block (pnx_nil false) psf13_t00011_batch.2.2.1

theorem psf13_t00037 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  phx_block (pnx_nil false) psf13_t00011_batch.2.2.2.1

theorem psf13_t00007 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,false,false,false,true,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  phx_block (pnx_nil false) psf13_t00011_batch.2.2.2.2

theorem psf13_t00000_batch : phxBlock (ppvVector false) (ppvMasks false) [] [false,false,false,false,false,true,false,false,false,false,true,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    phxBlock (ppvVector false) (ppvMasks false) [] [true,true,false,false,false,false,true,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    phxBlock (ppvVector false) (ppvMasks false) [] [true,true,false,false,false,false,false,false,false,false,false,true,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    phxBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,false,true,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    phxBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,true,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    phxBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,true,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t00000 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,true,false,false,false,false,true,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  phx_block (pnx_nil false) psf13_t00000_batch.1

theorem psf13_t00009 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,false,false,true,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  phx_block (pnx_nil false) psf13_t00000_batch.2.1

theorem psf13_t00019 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,false,false,false,false,false,false,false,true,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  phx_block (pnx_nil false) psf13_t00000_batch.2.2.1

theorem psf13_t00026 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,true,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  phx_block (pnx_nil false) psf13_t00000_batch.2.2.2.1

theorem psf13_t00028 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,true,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  phx_block (pnx_nil false) psf13_t00000_batch.2.2.2.2.1

theorem psf13_t00031 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,true,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  phx_block (pnx_nil false) psf13_t00000_batch.2.2.2.2.2

theorem psf13_t00001 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,true,false,false,false,false,true,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by
    apply phx_block (pnx_nil false)
    decide +kernel

theorem psf13_t00017 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,false,false,false,false,false,false,false,false,true,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by
    apply phx_block (pnx_nil false)
    decide +kernel

theorem psf13_t00035 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by
    apply phx_block (pnx_nil false)
    decide +kernel

theorem psf13_t00021 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,false,false,true,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by
    apply phx_block (pnx_nil false)
    decide +kernel

theorem psf13_t00012 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,false,false,false,false,false,false,true,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by
    apply phx_block (pnx_nil false)
    decide +kernel

theorem psf13_t00002 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,true,false,false,false,false,true,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00000 psf13_t00001

theorem psf13_t00004 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,false,false,false,false,true,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00002 psf13_t00003

theorem psf13_t00006 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,false,false,false,true,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00004 psf13_t00005

theorem psf13_t00008 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,false,false,true,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00006 psf13_t00007

theorem psf13_t00010 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,true,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00008 psf13_t00009

theorem psf13_t00013 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,false,false,false,false,false,true,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00011 psf13_t00012

theorem psf13_t00015 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,true,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00013 psf13_t00014

theorem psf13_t00018 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,false,false,false,false,false,false,false,true,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00016 psf13_t00017

theorem psf13_t00020 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,false,false,true,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00018 psf13_t00019

theorem psf13_t00022 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,false,true,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00021 psf13_t00020

theorem psf13_t00024 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,true,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00022 psf13_t00023

theorem psf13_t00025 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,true,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00024 psf13_t00015

theorem psf13_t00027 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,true,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00025 psf13_t00026

theorem psf13_t00029 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,true,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00027 psf13_t00028

theorem psf13_t00030 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,true,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00029 psf13_t00010

theorem psf13_t00032 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00030 psf13_t00031

theorem psf13_t00034 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00032 psf13_t00033

theorem psf13_t00036 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00034 psf13_t00035

theorem psf13_t00038 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00036 psf13_t00037

#print axioms psf13_t00016_batch
#print axioms psf13_t00016
#print axioms psf13_t00023
#print axioms psf13_t00033
#print axioms psf13_t00005
#print axioms psf13_t00011_batch
#print axioms psf13_t00011
#print axioms psf13_t00003
#print axioms psf13_t00014
#print axioms psf13_t00037
#print axioms psf13_t00007
#print axioms psf13_t00000_batch
#print axioms psf13_t00000
#print axioms psf13_t00009
#print axioms psf13_t00019
#print axioms psf13_t00026
#print axioms psf13_t00028
#print axioms psf13_t00031
#print axioms psf13_t00001
#print axioms psf13_t00017
#print axioms psf13_t00035
#print axioms psf13_t00021
#print axioms psf13_t00012
#print axioms psf13_t00002
#print axioms psf13_t00004
#print axioms psf13_t00006
#print axioms psf13_t00008
#print axioms psf13_t00010
#print axioms psf13_t00013
#print axioms psf13_t00015
#print axioms psf13_t00018
#print axioms psf13_t00020
#print axioms psf13_t00022
#print axioms psf13_t00024
#print axioms psf13_t00025
#print axioms psf13_t00027
#print axioms psf13_t00029
#print axioms psf13_t00030
#print axioms psf13_t00032
#print axioms psf13_t00034
#print axioms psf13_t00036
#print axioms psf13_t00038

end FiveSeedForest
