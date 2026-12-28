import Rosa53M007

open scoped Nat BigOperators
namespace FiveSeedForest

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 6200

theorem psf13_t03734_batch : pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,true,false,false,false,false,false,false,false,false,false,true,true,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,true,false,false,false,false,false,false,false,false,false,true,true,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,false,false,false,false,false,false,false,false,false,true,true,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,true,false,false,false,false,false,false,false,false,false,true,true,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,true,false,false,false,false,false,false,false,false,false,true,true,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t03734 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,true,false,false,false,false,false,false,false,false,false,true,true,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03734_batch.1

theorem psf13_t03740 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,false,false,false,false,false,false,false,false,true,true,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03734_batch.2.1

theorem psf13_t03742 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,false,false,false,false,false,false,false,true,true,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03734_batch.2.2.1

theorem psf13_t03736 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,true,false,false,false,false,false,false,false,false,false,true,true,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03734_batch.2.2.2.1

theorem psf13_t03738 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,false,false,false,false,false,false,false,false,false,true,true,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03734_batch.2.2.2.2

def psf13_k03728 : PnxKey :=
  (5,22154,17,308491230159057135003114796002895088849461055870073890198781952,308487693570315575101823877791952471482908851271954205293989077,[22153, 14173, 9241, 9157, 8053, 6793, 5323, 4597, 3001, 2887, 1933, 1801, 1291, 1153, 631, 73])

theorem psf13_t03728 : pnxDone false psf13_k03728 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

theorem psf13_t03729 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,true,true,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_cons psf13_t03728 (pnx_cons psf13_t03727 (pnx_nil false)))
    decide +kernel

theorem psf13_t03730 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,true,true,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_cons psf13_t03719 (pnx_cons psf13_t03720 (pnx_cons psf13_t03721 (pnx_cons psf13_t03722 (pnx_cons psf13_t03723 (pnx_cons psf13_t03724 (pnx_cons psf13_t03725 (pnx_cons psf13_t03726 (pnx_nil false)))))))))
    decide +kernel

theorem psf13_t03731 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,true,true,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03729 psf13_t03730

theorem psf13_t03732 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,true,true,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_cons psf13_t03707 (pnx_cons psf13_t03708 (pnx_cons psf13_t03709 (pnx_cons psf13_t03710 (pnx_cons psf13_t03711 (pnx_cons psf13_t03712 (pnx_cons psf13_t03713 (pnx_cons psf13_t03714 (pnx_cons psf13_t03715 (pnx_cons psf13_t03716 (pnx_cons psf13_t03717 (pnx_nil false))))))))))))
    decide +kernel

theorem psf13_t03733 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,true,true,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03731 psf13_t03732

theorem psf13_t03735 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,true,false,false,false,false,false,false,false,false,false,true,true,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03733 psf13_t03734

theorem psf13_t03737 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,false,false,false,false,false,false,false,false,false,true,true,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03735 psf13_t03736

theorem psf13_t03739 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,false,false,false,false,false,false,false,false,true,true,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03737 psf13_t03738

theorem psf13_t03741 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,false,false,false,false,false,false,false,true,true,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03739 psf13_t03740

theorem psf13_t03743 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,false,false,true,true,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03741 psf13_t03742

def psf13_k03744 : PnxKey :=
  (5,57038,16,41801972628224223354446171514036592030454483773321709958987776,41801934463216004173317472290847762001972211407348854576715501,[57037, 18481, 18313, 8053, 6793, 5323, 4597, 3001, 2887, 1933, 1801, 1291, 1153, 631, 373, 73])

theorem psf13_t03744 : pnxDone false psf13_k03744 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k03745 : PnxKey :=
  (5,22154,17,16236639501770581288636358811146468930066338299941325182599168,16236194398437661847464414620629077446468886909050221331262583,[22153, 18313, 9241, 8053, 6793, 5323, 4597, 3001, 2887, 1933, 1801, 1291, 1153, 631, 373, 73])

theorem psf13_t03745 : pnxDone false psf13_k03745 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

theorem psf13_t03746 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_cons psf13_t03745 (pnx_nil false))
    decide +kernel

#print axioms psf13_t03734_batch
#print axioms psf13_t03734
#print axioms psf13_t03740
#print axioms psf13_t03742
#print axioms psf13_t03736
#print axioms psf13_t03738
#print axioms psf13_t03728
#print axioms psf13_t03729
#print axioms psf13_t03730
#print axioms psf13_t03731
#print axioms psf13_t03732
#print axioms psf13_t03733
#print axioms psf13_t03735
#print axioms psf13_t03737
#print axioms psf13_t03739
#print axioms psf13_t03741
#print axioms psf13_t03743
#print axioms psf13_t03744
#print axioms psf13_t03745
#print axioms psf13_t03746

end FiveSeedForest
