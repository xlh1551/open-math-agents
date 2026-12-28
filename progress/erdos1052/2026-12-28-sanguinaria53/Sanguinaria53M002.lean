import Sanguinaria53M001

open scoped Nat BigOperators
namespace FiveSeedForest

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 6200

theorem psf13_t01303_batch : pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t01303 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t01303_batch.1

theorem psf13_t01305 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t01303_batch.2.1

theorem psf13_t01309 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t01303_batch.2.2.1

theorem psf13_t01307 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t01303_batch.2.2.2.1

theorem psf13_t01311 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t01303_batch.2.2.2.2

def psf13_k01295 : PnxKey :=
  (5,46094,17,114175899680091441913785263855010557615516629860352,114175681507443540874258542081261827776946888691667,[46093, 12553, 9241, 9157, 8053, 4663, 4597, 3001, 1933, 1291, 1153, 373])

theorem psf13_t01295 : pnxDone false psf13_k01295 = true :=
  by
    apply pyt_done (pnx_cons psf13_t01291 (pnx_cons psf13_t01292 (pnx_cons psf13_t01293 (pnx_nil false))))
    decide +kernel

def psf13_k01296 : PnxKey :=
  (5,49058,17,114176049340810468933476841757762764408688176267264,114175681507443540874258542081261827776946888691667,[49057, 12553, 9241, 9157, 8053, 4663, 4597, 3001, 1933, 1213, 1153, 373])

theorem psf13_t01296 : pnxDone false psf13_k01296 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k01297 : PnxKey :=
  (4,305414,16,5258590659800675755625458132856016390688818482452103168,5258589363188327162045725672636676001922842852472107019,[305413, 22153, 18313, 9241, 8053, 6277, 4663, 4597, 3001, 1291, 1213, 1153, 373])

theorem psf13_t01297 : pnxDone false psf13_k01297 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k01298 : PnxKey :=
  (5,22154,17,66564656680591240291827856514363695606941984307019776,66564422318839584329692730033375645593960036107241861,[22153, 18313, 9241, 8053, 6277, 4663, 4597, 3001, 1933, 1291, 1213, 1153, 373])

theorem psf13_t01298 : pnxDone false psf13_k01298 = true :=
  by
    apply pyt_done (pnx_cons psf13_t01297 (pnx_nil false))
    decide +kernel

def psf13_k01299 : PnxKey :=
  (5,22154,17,66564689720931928716729449205673226242902899109658624,66564422318839584329692730033375645593960036107241861,[22153, 18481, 9157, 8053, 6277, 4663, 4597, 3001, 1933, 1291, 1213, 1153, 373])

theorem psf13_t01299 : pnxDone false psf13_k01299 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

theorem psf13_t01300 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_cons psf13_t01299 (pnx_nil false))
    decide +kernel

theorem psf13_t01301 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_cons psf13_t01298 (pnx_nil false))
    decide +kernel

theorem psf13_t01302 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01300 psf13_t01301

theorem psf13_t01304 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01302 psf13_t01303

theorem psf13_t01306 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01304 psf13_t01305

theorem psf13_t01308 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01306 psf13_t01307

theorem psf13_t01310 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01308 psf13_t01309

theorem psf13_t01312 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,false,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01310 psf13_t01311

#print axioms psf13_t01303_batch
#print axioms psf13_t01303
#print axioms psf13_t01305
#print axioms psf13_t01309
#print axioms psf13_t01307
#print axioms psf13_t01311
#print axioms psf13_t01295
#print axioms psf13_t01296
#print axioms psf13_t01297
#print axioms psf13_t01298
#print axioms psf13_t01299
#print axioms psf13_t01300
#print axioms psf13_t01301
#print axioms psf13_t01302
#print axioms psf13_t01304
#print axioms psf13_t01306
#print axioms psf13_t01308
#print axioms psf13_t01310
#print axioms psf13_t01312

end FiveSeedForest
