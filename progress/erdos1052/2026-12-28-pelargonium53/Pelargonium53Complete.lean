import Pelargonium53Keys

open scoped Nat BigOperators
namespace FiveSeedForest

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 6200

theorem psf08_t00027 : pnxPiece true (ppvVector true) (ppvMasks true) [true,false,true,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  by
    apply pwl_block (pnx_nil true)
    decide +kernel

theorem psf08_t00010 : pnxPiece true (ppvVector true) (ppvMasks true) [true,false,false,false,false,false,false,false,true,true,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  by
    apply pwl_block (pnx_nil true)
    decide +kernel

theorem psf08_t00000_batch : pwlBlock (ppvVector true) (ppvMasks true) [] [false,false,false,false,true,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true ∧
    pwlBlock (ppvVector true) (ppvMasks true) [] [true,false,false,true,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true ∧
    pwlBlock (ppvVector true) (ppvMasks true) [] [true,false,false,false,false,true,true,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true ∧
    pwlBlock (ppvVector true) (ppvMasks true) [] [true,false,false,false,false,false,false,true,true,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true ∧
    pwlBlock (ppvVector true) (ppvMasks true) [] [true,true,true,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  by decide +kernel

theorem psf08_t00000 : pnxPiece true (ppvVector true) (ppvMasks true) [false,false,false,false,true,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pwl_block (pnx_nil true) psf08_t00000_batch.1

theorem psf08_t00003 : pnxPiece true (ppvVector true) (ppvMasks true) [true,false,false,true,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pwl_block (pnx_nil true) psf08_t00000_batch.2.1

theorem psf08_t00016 : pnxPiece true (ppvVector true) (ppvMasks true) [true,false,false,false,false,true,true,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pwl_block (pnx_nil true) psf08_t00000_batch.2.2.1

theorem psf08_t00012 : pnxPiece true (ppvVector true) (ppvMasks true) [true,false,false,false,false,false,false,true,true,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pwl_block (pnx_nil true) psf08_t00000_batch.2.2.2.1

theorem psf08_t00024 : pnxPiece true (ppvVector true) (ppvMasks true) [true,true,true,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pwl_block (pnx_nil true) psf08_t00000_batch.2.2.2.2

theorem psf08_t00001_batch : pwlBlock (ppvVector true) (ppvMasks true) [] [true,false,false,false,true,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true ∧
    pwlBlock (ppvVector true) (ppvMasks true) [] [false,false,true,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true ∧
    pwlBlock (ppvVector true) (ppvMasks true) [] [true,false,false,false,false,false,true,true,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true ∧
    pwlBlock (ppvVector true) (ppvMasks true) [] [true,false,true,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true ∧
    pwlBlock (ppvVector true) (ppvMasks true) [] [true,true,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true ∧
    pwlBlock (ppvVector true) (ppvMasks true) [] [true,false,false,false,true,true,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true ∧
    pwlBlock (ppvVector true) (ppvMasks true) [] [true,false,false,true,true,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true ∧
    pwlBlock (ppvVector true) (ppvMasks true) [] [true,false,true,true,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  by decide +kernel

theorem psf08_t00001 : pnxPiece true (ppvVector true) (ppvMasks true) [true,false,false,false,true,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pwl_block (pnx_nil true) psf08_t00001_batch.1

theorem psf08_t00026 : pnxPiece true (ppvVector true) (ppvMasks true) [false,false,true,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pwl_block (pnx_nil true) psf08_t00001_batch.2.1

theorem psf08_t00014 : pnxPiece true (ppvVector true) (ppvMasks true) [true,false,false,false,false,false,true,true,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pwl_block (pnx_nil true) psf08_t00001_batch.2.2.1

theorem psf08_t00005 : pnxPiece true (ppvVector true) (ppvMasks true) [true,false,true,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pwl_block (pnx_nil true) psf08_t00001_batch.2.2.2.1

theorem psf08_t00007 : pnxPiece true (ppvVector true) (ppvMasks true) [true,true,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pwl_block (pnx_nil true) psf08_t00001_batch.2.2.2.2.1

theorem psf08_t00018 : pnxPiece true (ppvVector true) (ppvMasks true) [true,false,false,false,true,true,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pwl_block (pnx_nil true) psf08_t00001_batch.2.2.2.2.2.1

theorem psf08_t00020 : pnxPiece true (ppvVector true) (ppvMasks true) [true,false,false,true,true,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pwl_block (pnx_nil true) psf08_t00001_batch.2.2.2.2.2.2.1

theorem psf08_t00022 : pnxPiece true (ppvVector true) (ppvMasks true) [true,false,true,true,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pwl_block (pnx_nil true) psf08_t00001_batch.2.2.2.2.2.2.2

theorem psf08_t00009 : pnxPiece true (ppvVector true) (ppvMasks true) [false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  by
    apply pwl_block (pnx_nil true)
    decide +kernel

theorem psf08_t00002 : pnxPiece true (ppvVector true) (ppvMasks true) [false,false,false,true,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pnx_join psf08_t00000 psf08_t00001

theorem psf08_t00004 : pnxPiece true (ppvVector true) (ppvMasks true) [false,false,true,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pnx_join psf08_t00002 psf08_t00003

theorem psf08_t00006 : pnxPiece true (ppvVector true) (ppvMasks true) [false,true,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pnx_join psf08_t00004 psf08_t00005

theorem psf08_t00008 : pnxPiece true (ppvVector true) (ppvMasks true) [true,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pnx_join psf08_t00006 psf08_t00007

theorem psf08_t00011 : pnxPiece true (ppvVector true) (ppvMasks true) [false,false,false,false,false,false,false,true,true,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pnx_join psf08_t00009 psf08_t00010

theorem psf08_t00013 : pnxPiece true (ppvVector true) (ppvMasks true) [false,false,false,false,false,false,true,true,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pnx_join psf08_t00011 psf08_t00012

theorem psf08_t00015 : pnxPiece true (ppvVector true) (ppvMasks true) [false,false,false,false,false,true,true,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pnx_join psf08_t00013 psf08_t00014

theorem psf08_t00017 : pnxPiece true (ppvVector true) (ppvMasks true) [false,false,false,false,true,true,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pnx_join psf08_t00015 psf08_t00016

theorem psf08_t00019 : pnxPiece true (ppvVector true) (ppvMasks true) [false,false,false,true,true,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pnx_join psf08_t00017 psf08_t00018

theorem psf08_t00021 : pnxPiece true (ppvVector true) (ppvMasks true) [false,false,true,true,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pnx_join psf08_t00019 psf08_t00020

theorem psf08_t00023 : pnxPiece true (ppvVector true) (ppvMasks true) [false,true,true,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pnx_join psf08_t00021 psf08_t00022

theorem psf08_t00025 : pnxPiece true (ppvVector true) (ppvMasks true) [true,true,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pnx_join psf08_t00023 psf08_t00024

theorem psf08_t00028 : pnxPiece true (ppvVector true) (ppvMasks true) [false,true,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pnx_join psf08_t00026 psf08_t00027

theorem psf08_t00029 : pnxPiece true (ppvVector true) (ppvMasks true) [true,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pnx_join psf08_t00028 psf08_t00025

#print axioms psf08_t00027
#print axioms psf08_t00010
#print axioms psf08_t00000_batch
#print axioms psf08_t00000
#print axioms psf08_t00003
#print axioms psf08_t00016
#print axioms psf08_t00012
#print axioms psf08_t00024
#print axioms psf08_t00001_batch
#print axioms psf08_t00001
#print axioms psf08_t00026
#print axioms psf08_t00014
#print axioms psf08_t00005
#print axioms psf08_t00007
#print axioms psf08_t00018
#print axioms psf08_t00020
#print axioms psf08_t00022
#print axioms psf08_t00009
#print axioms psf08_t00002
#print axioms psf08_t00004
#print axioms psf08_t00006
#print axioms psf08_t00008
#print axioms psf08_t00011
#print axioms psf08_t00013
#print axioms psf08_t00015
#print axioms psf08_t00017
#print axioms psf08_t00019
#print axioms psf08_t00021
#print axioms psf08_t00023
#print axioms psf08_t00025
#print axioms psf08_t00028
#print axioms psf08_t00029

end FiveSeedForest
