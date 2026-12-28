import Rosa53M001

open scoped Nat BigOperators
namespace FiveSeedForest

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 6200

theorem psf13_t03540_batch : pytBlock (ppvVector false) (ppvMasks false) [] [false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t03540 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03540_batch.1

theorem psf13_t03543 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03540_batch.2.1

theorem psf13_t03545 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03540_batch.2.2

def psf13_k03532 : PnxKey :=
  (5,74039282,15,204092799288787866592251028519478527999487977813338750976,204092798492045074949585994502144198791609202783681587511,[74039281, 18481, 16411, 9157, 6277, 5323, 3001, 2887, 1933, 1801, 1291, 1153, 631])

theorem psf13_t03532 : pnxDone false psf13_k03532 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k03533 : PnxKey :=
  (5,82994714,15,8469311765559213305619177660029983109037634166038431221618311168,8469311720153456135274727016055515082734375692399828611270708427,[82994713, 18481, 16411, 9157, 8053, 6277, 5323, 4597, 3001, 2887, 1933, 1801, 1291, 1153, 631])

theorem psf13_t03533 : pnxDone false psf13_k03533 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k03534 : PnxKey :=
  (5,84537134,15,2988122679398890349484689834673582886730865897629144159617024,2988122662722031942336888545505893214507950337955882122748551,[84537133, 18481, 16411, 9157, 8053, 6277, 5323, 4597, 3001, 1933, 1801, 1291, 1153, 631])

theorem psf13_t03534 : pnxDone false psf13_k03534 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k03535 : PnxKey :=
  (5,92196998,15,573296674727176408204253731068159977240131906175813913935872,573296670964154615533387058556523054405630250619361579318399,[92196997, 18481, 9157, 8053, 6277, 5323, 4597, 3001, 2887, 1933, 1801, 1291, 1153, 631])

theorem psf13_t03535 : pnxDone false psf13_k03535 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k03536 : PnxKey :=
  (5,85193834,15,13777692625952745365861321616546429489965348190570998423093248,13777692547802486874621701730856248427825162452317992928105077,[85193833, 18481, 16411, 9157, 8053, 6277, 5323, 4597, 3001, 2887, 1933, 1801, 1291, 1153])

theorem psf13_t03536 : pnxDone false psf13_k03536 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k03537 : PnxKey :=
  (5,101765114,15,1950923075580517628990122535961263202101327049422752439074816,1950923060785458871443092521445996396248992369409212295017649,[101765113, 18481, 16411, 9157, 8053, 6277, 4597, 3001, 2887, 1933, 1801, 1291, 1153, 631])

theorem psf13_t03537 : pnxDone false psf13_k03537 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k03538 : PnxKey :=
  (5,121647614,15,12413701099648286135845935744913931489163013594201124888214765568,12413700985570040674034153259501479833470471369538511628222674377,[121647613, 18481, 16411, 9157, 8053, 6277, 5323, 4597, 3001, 2887, 1933, 1801, 1291, 1153, 631])

theorem psf13_t03538 : pnxDone false psf13_k03538 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k03539 : PnxKey :=
  (5,102748238,15,3493864644209964848865095984852616801886421109871593659564032,3493864617385319638061962639882206539113557942453845096600809,[102748237, 18481, 16411, 9157, 8053, 6277, 5323, 4597, 2887, 1933, 1801, 1291, 1153, 631])

theorem psf13_t03539 : pnxDone false psf13_k03539 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

theorem psf13_t03541 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_cons psf13_t03524 (pnx_cons psf13_t03525 (pnx_cons psf13_t03526 (pnx_cons psf13_t03527 (pnx_cons psf13_t03528 (pnx_cons psf13_t03529 (pnx_cons psf13_t03530 (pnx_cons psf13_t03531 (pnx_cons psf13_t03532 (pnx_cons psf13_t03533 (pnx_cons psf13_t03534 (pnx_cons psf13_t03535 (pnx_cons psf13_t03536 (pnx_cons psf13_t03537 (pnx_cons psf13_t03538 (pnx_cons psf13_t03539 (pnx_nil false)))))))))))))))))
    decide +kernel

theorem psf13_t03542 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03540 psf13_t03541

theorem psf13_t03544 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03542 psf13_t03543

theorem psf13_t03546 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03544 psf13_t03545

def psf13_k03547 : PnxKey :=
  (5,208658,16,1935711876942456881170776887245258597665714262922604994101248,1935708870352415511310487020037654737793617865201701485766829,[208657, 18481, 18313, 8053, 6277, 5323, 4597, 3001, 2887, 1933, 1801, 1291, 1153, 631, 373])

theorem psf13_t03547 : pnxDone false psf13_k03547 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k03548 : PnxKey :=
  (5,22154,17,205524595529672847650926768404958338406430482444118942285824,205521448081489390474233096463659208183150467203167358623577,[22153, 18313, 9241, 8053, 6277, 5323, 4597, 3001, 2887, 1933, 1801, 1291, 1153, 631, 373])

theorem psf13_t03548 : pnxDone false psf13_k03548 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

theorem psf13_t03549 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_cons psf13_t03548 (pnx_nil false))
    decide +kernel

theorem psf13_t03550 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_cons psf13_t03547 (pnx_nil false))
    decide +kernel

theorem psf13_t03551 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03549 psf13_t03550

def psf13_k03552 : PnxKey :=
  (5,22154,17,205524697544811132456468822876027061704564607883368544075776,205521448081489390474233096463659208183150467203167358623577,[22153, 18481, 9157, 8053, 6277, 5323, 4597, 3001, 2887, 1933, 1801, 1291, 1153, 631, 373])

theorem psf13_t03552 : pnxDone false psf13_k03552 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

#print axioms psf13_t03540_batch
#print axioms psf13_t03540
#print axioms psf13_t03543
#print axioms psf13_t03545
#print axioms psf13_t03532
#print axioms psf13_t03533
#print axioms psf13_t03534
#print axioms psf13_t03535
#print axioms psf13_t03536
#print axioms psf13_t03537
#print axioms psf13_t03538
#print axioms psf13_t03539
#print axioms psf13_t03541
#print axioms psf13_t03542
#print axioms psf13_t03544
#print axioms psf13_t03546
#print axioms psf13_t03547
#print axioms psf13_t03548
#print axioms psf13_t03549
#print axioms psf13_t03550
#print axioms psf13_t03551
#print axioms psf13_t03552

end FiveSeedForest
