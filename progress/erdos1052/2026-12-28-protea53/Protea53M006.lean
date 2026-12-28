import Protea53M005

open scoped Nat BigOperators
namespace FiveSeedForest

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 6200

theorem psf13_t02995 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  by
    apply prm_block (pnx_nil false)
    decide +kernel

theorem psf13_t02985_batch : prmBlock (ppvVector false) (ppvMasks false) [] [false,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [false,true,false,false,false,false,true,false,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [false,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t02985 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02985_batch.1

theorem psf13_t02999 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,false,false,true,false,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02985_batch.2.1

theorem psf13_t03015 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02985_batch.2.2.1

theorem psf13_t02989 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02985_batch.2.2.2.1

theorem psf13_t02987 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02985_batch.2.2.2.2.1

theorem psf13_t02993 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02985_batch.2.2.2.2.2

theorem psf13_t02991_batch : prmBlock (ppvVector false) (ppvMasks false) [] [false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [false,false,false,false,false,true,false,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [false,false,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [false,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [false,true,true,false,false,false,false,true,false,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [false,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,true,false,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,false,true,false,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,true,false,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t02991 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02991_batch.1

theorem psf13_t03001 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,true,false,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02991_batch.2.1

theorem psf13_t03010 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02991_batch.2.2.1

theorem psf13_t03013 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02991_batch.2.2.2.1

theorem psf13_t02997 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,true,false,false,false,false,true,false,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02991_batch.2.2.2.2.1

theorem psf13_t03020 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02991_batch.2.2.2.2.2.1

theorem psf13_t03003 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,true,false,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02991_batch.2.2.2.2.2.2.1

theorem psf13_t03006 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02991_batch.2.2.2.2.2.2.2.1

theorem psf13_t03008 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02991_batch.2.2.2.2.2.2.2.2.1

theorem psf13_t03018 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02991_batch.2.2.2.2.2.2.2.2.2

theorem psf13_t02986 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02985 psf13_t02984

theorem psf13_t02988 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02986 psf13_t02987

theorem psf13_t02990 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02988 psf13_t02989

theorem psf13_t02992 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02991 psf13_t02990

theorem psf13_t02994 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02992 psf13_t02993

theorem psf13_t02996 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,true,false,false,false,false,true,false,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02994 psf13_t02995

theorem psf13_t02998 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,false,false,true,false,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02997 psf13_t02996

theorem psf13_t03000 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,true,false,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02999 psf13_t02998

theorem psf13_t03002 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,true,false,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03001 psf13_t03000

theorem psf13_t03004 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,false,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03002 psf13_t03003

theorem psf13_t03005 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03004 psf13_t02975

theorem psf13_t03007 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03005 psf13_t03006

theorem psf13_t03009 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03007 psf13_t03008

theorem psf13_t03011 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03010 psf13_t03009

theorem psf13_t03012 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03011 psf13_t02970

theorem psf13_t03014 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03013 psf13_t03012

theorem psf13_t03016 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03015 psf13_t03014

theorem psf13_t03017 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03016 psf13_t02895

theorem psf13_t03019 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03017 psf13_t03018

theorem psf13_t03021 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03020 psf13_t03019

#print axioms psf13_t02995
#print axioms psf13_t02985_batch
#print axioms psf13_t02985
#print axioms psf13_t02999
#print axioms psf13_t03015
#print axioms psf13_t02989
#print axioms psf13_t02987
#print axioms psf13_t02993
#print axioms psf13_t02991_batch
#print axioms psf13_t02991
#print axioms psf13_t03001
#print axioms psf13_t03010
#print axioms psf13_t03013
#print axioms psf13_t02997
#print axioms psf13_t03020
#print axioms psf13_t03003
#print axioms psf13_t03006
#print axioms psf13_t03008
#print axioms psf13_t03018
#print axioms psf13_t02986
#print axioms psf13_t02988
#print axioms psf13_t02990
#print axioms psf13_t02992
#print axioms psf13_t02994
#print axioms psf13_t02996
#print axioms psf13_t02998
#print axioms psf13_t03000
#print axioms psf13_t03002
#print axioms psf13_t03004
#print axioms psf13_t03005
#print axioms psf13_t03007
#print axioms psf13_t03009
#print axioms psf13_t03011
#print axioms psf13_t03012
#print axioms psf13_t03014
#print axioms psf13_t03016
#print axioms psf13_t03017
#print axioms psf13_t03019
#print axioms psf13_t03021

end FiveSeedForest
