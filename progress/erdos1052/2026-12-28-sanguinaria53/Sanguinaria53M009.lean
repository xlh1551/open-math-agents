import Sanguinaria53M008

open scoped Nat BigOperators
namespace FiveSeedForest

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 6200

theorem psf13_t01602_batch : pytBlock (ppvVector false) (ppvMasks false) [] [true,true,false,true,false,true,false,false,false,false,false,false,true,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,true,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,true,false,false,false,true,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,true,false,false,false,true,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,false,false,false,true,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,false,true,false,false,false,false,false,false,true,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,true,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,true,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,true,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t01602 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,true,false,true,false,false,false,false,false,false,true,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t01602_batch.1

theorem psf13_t02456 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t01602_batch.2.1

theorem psf13_t01621 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t01602_batch.2.2.1

theorem psf13_t02454 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t01602_batch.2.2.2.1

theorem psf13_t01595 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,false,false,false,true,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t01602_batch.2.2.2.2.1

theorem psf13_t01597 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,false,false,true,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t01602_batch.2.2.2.2.2.1

theorem psf13_t01599 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,false,true,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t01602_batch.2.2.2.2.2.2.1

theorem psf13_t01606 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,true,false,false,false,false,false,false,true,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t01602_batch.2.2.2.2.2.2.2.1

theorem psf13_t01614 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,true,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t01602_batch.2.2.2.2.2.2.2.2.1

theorem psf13_t01616 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,true,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t01602_batch.2.2.2.2.2.2.2.2.2.1

theorem psf13_t01619 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t01602_batch.2.2.2.2.2.2.2.2.2.2

theorem psf13_t02466 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,true,true,false,true,true,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_nil false)
    decide +kernel

theorem psf13_t01608_batch : pytBlock (ppvVector false) (ppvMasks false) [] [false,false,true,false,false,false,false,false,false,true,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,true,false,false,false,true,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t01608 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,false,false,false,false,false,true,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t01608_batch.1

theorem psf13_t01593 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,true,false,false,false,true,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t01608_batch.2

theorem psf13_t01612_batch : pytBlock (ppvVector false) (ppvMasks false) [] [false,false,false,false,false,false,false,true,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,false,false,false,false,false,false,true,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t01612 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,true,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t01612_batch.1

theorem psf13_t01610 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,false,false,false,false,true,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t01612_batch.2

theorem psf13_t01604 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,true,false,false,false,false,false,false,true,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_nil false)
    decide +kernel

theorem psf13_t01601 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,true,false,true,false,false,false,false,false,false,true,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_nil false)
    decide +kernel

theorem psf13_t01594 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,false,false,false,true,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01592 psf13_t01593

theorem psf13_t01596 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,false,false,true,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01594 psf13_t01595

theorem psf13_t01598 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,false,true,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01596 psf13_t01597

theorem psf13_t01600 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,true,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01598 psf13_t01599

theorem psf13_t01603 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,true,false,false,false,false,false,false,true,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01601 psf13_t01602

theorem psf13_t01605 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,true,false,false,false,false,false,false,true,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01604 psf13_t01603

theorem psf13_t01607 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,false,false,false,false,false,true,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01605 psf13_t01606

theorem psf13_t01609 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,false,false,false,false,true,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01608 psf13_t01607

theorem psf13_t01611 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,true,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01609 psf13_t01610

theorem psf13_t01613 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,true,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01612 psf13_t01611

theorem psf13_t01615 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,true,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01613 psf13_t01614

theorem psf13_t01617 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,true,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01615 psf13_t01616

theorem psf13_t01618 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01617 psf13_t01600

theorem psf13_t01620 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01618 psf13_t01619

theorem psf13_t01622 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01620 psf13_t01621

theorem psf13_t01623 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01622 psf13_t01569

def psf13_k02458 : PnxKey :=
  (4,25247618,15,1298640135192152820323362289138619609460383763911918346043392,1298640128211114203790579899518932925355211985515065553742303,[25247617, 22153, 18481, 12553, 9157, 8053, 7207, 4597, 3001, 1933, 1291, 1213, 1153, 373])

theorem psf13_t02458 : pnxDone false psf13_k02458 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k02459 : PnxKey :=
  (4,24681338,15,983356215308778638153523999499675378537397438117636472832,983356210916217179302550700783058412359571613412284012553,[24681337, 22153, 18481, 12553, 9157, 8053, 7207, 4597, 3001, 1933, 1213, 1153, 373])

theorem psf13_t02459 : pnxDone false psf13_k02459 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k02460 : PnxKey :=
  (4,26383082,15,1357044028219594681865211812532233096873327535599617919942656,1357044018611353330439789619621136850301934897035703991551147,[26383081, 22153, 18481, 12553, 9157, 8053, 7207, 4597, 3001, 1933, 1291, 1213, 1153, 373])

theorem psf13_t02460 : pnxDone false psf13_k02460 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k02461 : PnxKey :=
  (4,31236854,15,1606703357504884694740746435260268617178065437102570841571328,1606703336666130466689277019978976948443756354781041819575909,[31236853, 22153, 18481, 12553, 9157, 8053, 7207, 4597, 3001, 1933, 1291, 1213, 1153, 373])

theorem psf13_t02461 : pnxDone false psf13_k02461 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k02462 : PnxKey :=
  (4,30848438,15,1586724735096647306243498592547110140707665699177062399475712,1586724715156598433426593709329570503402692678256554650048773,[30848437, 22153, 18481, 12553, 9157, 8053, 7207, 4597, 3001, 1933, 1291, 1213, 1153, 373])

theorem psf13_t02462 : pnxDone false psf13_k02462 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k02463 : PnxKey :=
  (4,28600814,15,1139516357093382546019431816060139248625482389154266349568,1139516345676214844140009845441357676923001858119873418459,[28600813, 22153, 18481, 12553, 9157, 8053, 7207, 4597, 3001, 1933, 1213, 1153, 373])

theorem psf13_t02463 : pnxDone false psf13_k02463 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k02464 : PnxKey :=
  (4,38533862,15,1982033332433537195573681963818976569662820572937187608231936,1982033294711183510266437124802681493869799504673412555943277,[38533861, 22153, 18481, 12553, 9157, 8053, 7207, 4597, 3001, 1933, 1291, 1213, 1153, 373])

theorem psf13_t02464 : pnxDone false psf13_k02464 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k02465 : PnxKey :=
  (5,22154,16,102872293665746974878727151884363550782664658126897152,102872289038206630327706946415216906827029146711191967,[22153, 18481, 12553, 9157, 8053, 7207, 4597, 3001, 1933, 1291, 1213, 1153, 373])

theorem psf13_t02465 : pnxDone false psf13_k02465 = true :=
  by
    apply pyt_done (pnx_cons psf13_t02458 (pnx_cons psf13_t02459 (pnx_cons psf13_t02460 (pnx_cons psf13_t02461 (pnx_cons psf13_t02462 (pnx_cons psf13_t02463 (pnx_cons psf13_t02464 (pnx_nil false))))))))
    decide +kernel

#print axioms psf13_t01602_batch
#print axioms psf13_t01602
#print axioms psf13_t02456
#print axioms psf13_t01621
#print axioms psf13_t02454
#print axioms psf13_t01595
#print axioms psf13_t01597
#print axioms psf13_t01599
#print axioms psf13_t01606
#print axioms psf13_t01614
#print axioms psf13_t01616
#print axioms psf13_t01619
#print axioms psf13_t02466
#print axioms psf13_t01608_batch
#print axioms psf13_t01608
#print axioms psf13_t01593
#print axioms psf13_t01612_batch
#print axioms psf13_t01612
#print axioms psf13_t01610
#print axioms psf13_t01604
#print axioms psf13_t01601
#print axioms psf13_t01594
#print axioms psf13_t01596
#print axioms psf13_t01598
#print axioms psf13_t01600
#print axioms psf13_t01603
#print axioms psf13_t01605
#print axioms psf13_t01607
#print axioms psf13_t01609
#print axioms psf13_t01611
#print axioms psf13_t01613
#print axioms psf13_t01615
#print axioms psf13_t01617
#print axioms psf13_t01618
#print axioms psf13_t01620
#print axioms psf13_t01622
#print axioms psf13_t01623
#print axioms psf13_t02458
#print axioms psf13_t02459
#print axioms psf13_t02460
#print axioms psf13_t02461
#print axioms psf13_t02462
#print axioms psf13_t02463
#print axioms psf13_t02464
#print axioms psf13_t02465

end FiveSeedForest
