import Santolina53M002

open scoped Nat BigOperators
namespace FiveSeedForest

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 6200

theorem psf13_t01024_batch : pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,false,false,true,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,false,true,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,true,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,false,false,false,false,true,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,true,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,true,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t01024 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t01024_batch.1

theorem psf13_t01034 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,true,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t01024_batch.2.1

theorem psf13_t01026 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t01024_batch.2.2.1

theorem psf13_t01036 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,true,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t01024_batch.2.2.2.1

theorem psf13_t01040 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,true,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t01024_batch.2.2.2.2.1

theorem psf13_t01028 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t01024_batch.2.2.2.2.2.1

theorem psf13_t01030 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,false,false,true,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t01024_batch.2.2.2.2.2.2.1

theorem psf13_t01038 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,true,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t01024_batch.2.2.2.2.2.2.2.1

theorem psf13_t01042 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,true,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t01024_batch.2.2.2.2.2.2.2.2

theorem psf13_t01023 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_nil false)
    decide +kernel

def psf13_k01018 : PnxKey :=
  (5,46094,17,7998330336399777981441691230812249317073780192837632,7998306951916176468612532605797868040585068886768883,[46093, 9241, 8053, 6277, 5323, 4663, 4597, 3001, 1933, 1291, 1153, 373, 241])

theorem psf13_t01018 : pnxDone false psf13_k01018 = true :=
  by
    apply pyt_done (pnx_cons psf13_t00992 (pnx_nil false))
    decide +kernel

def psf13_k01019 : PnxKey :=
  (5,57038,17,12005543810401688062188294490133421877365279427284434944,12005458734826180879387411441302599928918188399040093383,[57037, 9241, 8053, 6277, 5323, 4663, 4597, 3001, 1933, 1291, 1213, 1153, 373, 241])

theorem psf13_t01019 : pnxDone false psf13_k01019 = true :=
  by
    apply pyt_done (pnx_cons psf13_t01016 (pnx_nil false))
    decide +kernel

def psf13_k01020 : PnxKey :=
  (5,49058,17,7998340820537608427100355499223285069102052198580224,7998306951916176468612532605797868040585068886768883,[49057, 9241, 8053, 6277, 5323, 4663, 4597, 3001, 1933, 1213, 1153, 373, 241])

theorem psf13_t01020 : pnxDone false psf13_k01020 = true :=
  by
    apply pyt_done (pnx_cons psf13_t01006 (pnx_nil false))
    decide +kernel

def psf13_k01021 : PnxKey :=
  (4,142358,16,331908931893069861485654548261763102208864289154725874499584,331908598979247408993013560216934399919049092463840914342231,[142357, 22153, 12553, 8053, 5323, 4663, 4621, 4597, 3001, 1933, 1291, 1213, 1153, 373, 241])

theorem psf13_t01021 : pnxDone false psf13_k01021 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k01022 : PnxKey :=
  (5,22154,17,4663050385904028063047894353797327875817336543404621824,4663012952967130881201106509180157067661095160986258789,[22153, 12553, 8053, 5323, 4663, 4621, 4597, 3001, 1933, 1291, 1213, 1153, 373, 241])

theorem psf13_t01022 : pnxDone false psf13_k01022 = true :=
  by
    apply pyt_done (pnx_cons psf13_t01021 (pnx_nil false))
    decide +kernel

theorem psf13_t01025 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01023 psf13_t01024

theorem psf13_t01027 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01025 psf13_t01026

theorem psf13_t01029 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01027 psf13_t01028

theorem psf13_t01031 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,false,true,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01029 psf13_t01030

theorem psf13_t01032 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,false,true,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_cons psf13_t01022 (pnx_nil false))
    decide +kernel

theorem psf13_t01033 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,true,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01031 psf13_t01032

theorem psf13_t01035 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,true,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01033 psf13_t01034

theorem psf13_t01037 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,true,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01035 psf13_t01036

theorem psf13_t01039 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,true,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01037 psf13_t01038

theorem psf13_t01041 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,true,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01039 psf13_t01040

theorem psf13_t01043 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01041 psf13_t01042

#print axioms psf13_t01024_batch
#print axioms psf13_t01024
#print axioms psf13_t01034
#print axioms psf13_t01026
#print axioms psf13_t01036
#print axioms psf13_t01040
#print axioms psf13_t01028
#print axioms psf13_t01030
#print axioms psf13_t01038
#print axioms psf13_t01042
#print axioms psf13_t01023
#print axioms psf13_t01018
#print axioms psf13_t01019
#print axioms psf13_t01020
#print axioms psf13_t01021
#print axioms psf13_t01022
#print axioms psf13_t01025
#print axioms psf13_t01027
#print axioms psf13_t01029
#print axioms psf13_t01031
#print axioms psf13_t01032
#print axioms psf13_t01033
#print axioms psf13_t01035
#print axioms psf13_t01037
#print axioms psf13_t01039
#print axioms psf13_t01041
#print axioms psf13_t01043

end FiveSeedForest
