import Saxifrage53Complete

open scoped Nat BigOperators
namespace FiveSeedForest

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 6200

theorem psf13_t01640 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,true,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_nil false)
    decide +kernel

theorem psf13_t01625 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,true,false,false,true,true,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_nil false)
    decide +kernel

theorem psf13_t01645_batch : pytBlock (ppvVector false) (ppvMasks false) [] [true,true,false,false,true,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,true,false,false,true,true,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,true,false,false,true,true,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,true,false,false,true,true,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,true,false,false,true,true,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,false,false,true,true,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,true,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,true,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t01645 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,true,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t01645_batch.1

theorem psf13_t01628 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,true,false,false,true,true,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t01645_batch.2.1

theorem psf13_t01630 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,true,false,false,true,true,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t01645_batch.2.2.1

theorem psf13_t01634 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,false,true,true,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t01645_batch.2.2.2.1

theorem psf13_t01632 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,false,false,true,true,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t01645_batch.2.2.2.2.1

theorem psf13_t01636 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,true,true,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t01645_batch.2.2.2.2.2.1

theorem psf13_t01642 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,true,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t01645_batch.2.2.2.2.2.2.1

theorem psf13_t01649 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t01645_batch.2.2.2.2.2.2.2

theorem psf13_t01647_batch : pytBlock (ppvVector false) (ppvMasks false) [] [false,false,false,true,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [false,true,false,false,true,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t01647 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t01647_batch.1

theorem psf13_t01644 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,true,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t01647_batch.2

theorem psf13_t01638 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,true,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_nil false)
    decide +kernel

def psf13_k01624 : PnxKey :=
  (5,49058,16,12361023076628815458115835168766985145874494838013952,12361019834779545451492095845323977880904197370461001,[49057, 12553, 9241, 8053, 7207, 5323, 4597, 3001, 1933, 1213, 1153, 373, 241])

theorem psf13_t01624 : pnxDone false psf13_k01624 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

theorem psf13_t01626 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,true,false,false,true,true,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_cons psf13_t01624 (pnx_nil false))
    decide +kernel

theorem psf13_t01627 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,true,false,false,true,true,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01625 psf13_t01626

theorem psf13_t01629 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,true,false,false,true,true,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01627 psf13_t01628

theorem psf13_t01631 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,false,false,true,true,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01629 psf13_t01630

theorem psf13_t01633 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,false,true,true,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01631 psf13_t01632

theorem psf13_t01635 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,true,true,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01633 psf13_t01634

theorem psf13_t01637 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,true,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01635 psf13_t01636

theorem psf13_t01639 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,true,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01638 psf13_t01637

theorem psf13_t01641 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,true,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01639 psf13_t01640

theorem psf13_t01643 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01641 psf13_t01642

theorem psf13_t01646 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01644 psf13_t01645

theorem psf13_t01648 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01647 psf13_t01646

theorem psf13_t01650 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01648 psf13_t01649

theorem psf13_t01651 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01650 psf13_t01643

def psf13_k01939 : PnxKey :=
  (2,9114390098,14,1980633319542687347204758644306973781874290049940366988875151770602814570496,1980633319522949099706819791683399585178487419653209348052105470263758465709,[9114390097, 77900161, 2166721, 237157, 18313, 14173, 9241, 8053, 6277, 5323, 4597, 1933, 1291, 1213, 1153])

theorem psf13_t01939 : pnxDone false psf13_k01939 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k01940 : PnxKey :=
  (2,8909963018,14,1499775060083758288447781588661171760254983691802443559022084928468156416,1499775060072587476893661048634498243336948558431534266561707024421176459,[8909963017, 77900161, 2166721, 237157, 18313, 14173, 9241, 8053, 6277, 5323, 4597, 1933, 1213, 1153])

theorem psf13_t01940 : pnxDone false psf13_k01940 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k01941 : PnxKey :=
  (2,9440555498,14,446271871494033303437342400773156396030702603789822575086283273619898368,446271871487894268910335941611125302496180017417123605573112870872826597,[9440555497, 77900161, 2166721, 237157, 18313, 14173, 9241, 8053, 6277, 5323, 1933, 1291, 1213, 1153])

theorem psf13_t01941 : pnxDone false psf13_k01941 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k01942 : PnxKey :=
  (2,10132900082,14,2201964071148467489546467454703632576285029506002088633966744234167548510208,2201964071102239882787718314655346955580116663033789473253720510208985649981,[10132900081, 77900161, 2166721, 237157, 18313, 14173, 9241, 8053, 6277, 5323, 4597, 1933, 1291, 1213, 1153])

theorem psf13_t01942 : pnxDone false psf13_k01942 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k01943 : PnxKey :=
  (2,9151716794,14,81273332998095310814225259498916857014251009821945634220597409480704,81273332997249001804832624587711765160477147590078966594994148765767,[9151716793, 77900161, 2166721, 237157, 18313, 14173, 9241, 8053, 6277, 1933, 1291, 1213, 1153])

theorem psf13_t01943 : pnxDone false psf13_k01943 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k01944 : PnxKey :=
  (2,10280442062,14,121991272831604594965914577630076980017653680074490546207149410545565696,121991272828870751709053769506155359505876198532708528859086217297416267,[10280442061, 77900161, 2166721, 237157, 14173, 9241, 8053, 6277, 5323, 4597, 1933, 1291, 1213, 1153])

theorem psf13_t01944 : pnxDone false psf13_k01944 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k01945 : PnxKey :=
  (2,11889882518,14,2583771072775301327408936842233351376630735487881436281428738646736024109056,2583771072683378204952486286100243513915718453662528703629216352198888583319,[11889882517, 77900161, 2166721, 237157, 18313, 14173, 9241, 8053, 6277, 5323, 4597, 1933, 1291, 1213, 1153])

theorem psf13_t01945 : pnxDone false psf13_k01945 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k01946 : PnxKey :=
  (2,10228765634,14,1832478531464218763932921485373985372821693981099614216132606262090661888,1832478531424053163372898601833103769262065463520739345268305798868675369,[10228765633, 77900161, 2166721, 237157, 18313, 14173, 9241, 8053, 6277, 5323, 4597, 1933, 1291, 1153])

theorem psf13_t01946 : pnxDone false psf13_k01946 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

#print axioms psf13_t01640
#print axioms psf13_t01625
#print axioms psf13_t01645_batch
#print axioms psf13_t01645
#print axioms psf13_t01628
#print axioms psf13_t01630
#print axioms psf13_t01634
#print axioms psf13_t01632
#print axioms psf13_t01636
#print axioms psf13_t01642
#print axioms psf13_t01649
#print axioms psf13_t01647_batch
#print axioms psf13_t01647
#print axioms psf13_t01644
#print axioms psf13_t01638
#print axioms psf13_t01624
#print axioms psf13_t01626
#print axioms psf13_t01627
#print axioms psf13_t01629
#print axioms psf13_t01631
#print axioms psf13_t01633
#print axioms psf13_t01635
#print axioms psf13_t01637
#print axioms psf13_t01639
#print axioms psf13_t01641
#print axioms psf13_t01643
#print axioms psf13_t01646
#print axioms psf13_t01648
#print axioms psf13_t01650
#print axioms psf13_t01651
#print axioms psf13_t01939
#print axioms psf13_t01940
#print axioms psf13_t01941
#print axioms psf13_t01942
#print axioms psf13_t01943
#print axioms psf13_t01944
#print axioms psf13_t01945
#print axioms psf13_t01946

end FiveSeedForest
