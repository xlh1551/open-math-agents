import Scilla53M016

open scoped Nat BigOperators
namespace FiveSeedForest

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 6200

def psf13_k01935 : PnxKey :=
  (5,22154,18,151968599703254857217656376906648168074478259883999232,151967832086407352903638119510159492771116308848608777,[22153, 12553, 9241, 9157, 8053, 5323, 4597, 3001, 1933, 1291, 1213, 1153, 373])

theorem psf13_t01935 : pnxDone false psf13_k01935 = true :=
  by
    apply pyt_done (pnx_cons psf13_t01924 (pnx_cons psf13_t01925 (pnx_cons psf13_t01926 (pnx_cons psf13_t01927 (pnx_cons psf13_t01928 (pnx_cons psf13_t01929 (pnx_cons psf13_t01930 (pnx_cons psf13_t01931 (pnx_cons psf13_t01932 (pnx_cons psf13_t01933 (pnx_nil false)))))))))))
    decide +kernel

def psf13_k01936 : PnxKey :=
  (5,46094,18,260672663091197403091176907355874414834825228713984,260665235139635253694061954562880776622841010031919,[46093, 12553, 9241, 9157, 8053, 5323, 4597, 3001, 1933, 1291, 1153, 373])

theorem psf13_t01936 : pnxDone false psf13_k01936 = true :=
  by
    apply pyt_done (pnx_cons psf13_t01934 (pnx_nil false))
    decide +kernel

def psf13_k01937 : PnxKey :=
  (5,49058,18,260673004778526324740680775756625003194272855359488,260665235139635253694061954562880776622841010031919,[49057, 12553, 9241, 9157, 8053, 5323, 4597, 3001, 1933, 1213, 1153, 373])

theorem psf13_t01937 : pnxDone false psf13_k01937 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k01938 : PnxKey :=
  (5,24548,17,84195666882945808245425249039125458893247367069302784,84194870950102186943182011323810490849177646240309837,[24547, 12553, 9241, 9157, 8053, 5323, 4597, 3001, 1933, 1291, 1213, 1153, 373])

theorem psf13_t01938 : pnxDone false psf13_k01938 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

theorem psf13_t02084 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_cons psf13_t01935 (pnx_cons psf13_t01936 (pnx_cons psf13_t01937 (pnx_cons psf13_t01938 (pnx_nil false)))))
    decide +kernel

theorem psf13_t02085 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02083 psf13_t02084

theorem psf13_t02087 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02085 psf13_t02086

theorem psf13_t02089 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02087 psf13_t02088

theorem psf13_t02091 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02089 psf13_t02090

theorem psf13_t02093 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02091 psf13_t02092

theorem psf13_t02095 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02093 psf13_t02094

theorem psf13_t02136 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02135 psf13_t02095

theorem psf13_t02199 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02198 psf13_t02136

theorem psf13_t02201 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02199 psf13_t02200

theorem psf13_t02262 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02261 psf13_t02201

theorem psf13_t02263 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02262 psf13_t01651

theorem psf13_t02265 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02263 psf13_t02264

theorem psf13_t02267 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02265 psf13_t02266

theorem psf13_t02269 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02267 psf13_t02268

theorem psf13_t02453 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02452 psf13_t02269

theorem psf13_t02455 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02453 psf13_t02454

theorem psf13_t02457 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02455 psf13_t02456

theorem psf13_t02563 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02562 psf13_t02457

theorem psf13_t02564 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02563 psf13_t01623

theorem psf13_t02565 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02564 psf13_t01520

theorem psf13_t02569 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02568 psf13_t02565

theorem psf13_t02625 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02624 psf13_t02569

theorem psf13_t02653 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02652 psf13_t02625

theorem psf13_t02655 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02653 psf13_t02654

theorem psf13_t02656 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02655 psf13_t00976

theorem psf13_t02658 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02656 psf13_t02657

theorem psf13_t02660 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02658 psf13_t02659

theorem psf13_t02678 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02677 psf13_t02660

theorem psf13_t02680 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02678 psf13_t02679

theorem psf13_t02682 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02681 psf13_t02680

theorem psf13_t02684 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02683 psf13_t02682

theorem psf13_t02686 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02684 psf13_t02685

theorem psf13_t02688 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02686 psf13_t02687

theorem psf13_t02750 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02749 psf13_t02688

theorem psf13_t02752 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02751 psf13_t02750

theorem psf13_t02754 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02753 psf13_t02752

theorem psf13_t02756 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02754 psf13_t02755

theorem psf13_t02758 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02757 psf13_t02756

theorem psf13_t02760 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02758 psf13_t02759

theorem psf13_t03023 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03021 psf13_t03022

theorem psf13_t03025 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03024 psf13_t03023

theorem psf13_t04006 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t04004 psf13_t04005

theorem psf13_t04008 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t04007 psf13_t04006

theorem psf13_t04009 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t04008 psf13_t03025

theorem psf13_t04011 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t04010 psf13_t04009

theorem psf13_t04013 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t04012 psf13_t04011

theorem psf13_t04014 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,true,true,true,true] = true :=
  pnx_join psf13_t04013 psf13_t02760

theorem psf13_t04016 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,true,true,true] = true :=
  pnx_join psf13_t04015 psf13_t04014

theorem psf13_t04018 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,true,true] = true :=
  pnx_join psf13_t04017 psf13_t04016

theorem psf13_t04020 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,true] = true :=
  pnx_join psf13_t04019 psf13_t04018

theorem psf13_t04022 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true] = true :=
  pnx_join psf13_t04021 psf13_t04020

theorem psf13_t04024 : pnxPiece false (ppvVector false) (ppvMasks false) [true] = true :=
  pnx_join psf13_t04023 psf13_t04022

theorem psf13_t04026 : pnxPiece false (ppvVector false) (ppvMasks false) [] = true :=
  pnx_join psf13_t04025 psf13_t04024

#print axioms psf13_t01935
#print axioms psf13_t01936
#print axioms psf13_t01937
#print axioms psf13_t01938
#print axioms psf13_t02084
#print axioms psf13_t02085
#print axioms psf13_t02087
#print axioms psf13_t02089
#print axioms psf13_t02091
#print axioms psf13_t02093
#print axioms psf13_t02095
#print axioms psf13_t02136
#print axioms psf13_t02199
#print axioms psf13_t02201
#print axioms psf13_t02262
#print axioms psf13_t02263
#print axioms psf13_t02265
#print axioms psf13_t02267
#print axioms psf13_t02269
#print axioms psf13_t02453
#print axioms psf13_t02455
#print axioms psf13_t02457
#print axioms psf13_t02563
#print axioms psf13_t02564
#print axioms psf13_t02565
#print axioms psf13_t02569
#print axioms psf13_t02625
#print axioms psf13_t02653
#print axioms psf13_t02655
#print axioms psf13_t02656
#print axioms psf13_t02658
#print axioms psf13_t02660
#print axioms psf13_t02678
#print axioms psf13_t02680
#print axioms psf13_t02682
#print axioms psf13_t02684
#print axioms psf13_t02686
#print axioms psf13_t02688
#print axioms psf13_t02750
#print axioms psf13_t02752
#print axioms psf13_t02754
#print axioms psf13_t02756
#print axioms psf13_t02758
#print axioms psf13_t02760
#print axioms psf13_t03023
#print axioms psf13_t03025
#print axioms psf13_t04006
#print axioms psf13_t04008
#print axioms psf13_t04009
#print axioms psf13_t04011
#print axioms psf13_t04013
#print axioms psf13_t04014
#print axioms psf13_t04016
#print axioms psf13_t04018
#print axioms psf13_t04020
#print axioms psf13_t04022
#print axioms psf13_t04024
#print axioms psf13_t04026

end FiveSeedForest
