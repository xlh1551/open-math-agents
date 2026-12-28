import Scilla53M001

open scoped Nat BigOperators
namespace FiveSeedForest

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 6200

def psf13_k01713 : PnxKey :=
  (2,320332742,15,2211076471934586169922999274987618087201101912164089746969120997376,2211076470497778934084231413959766634869293811819635532497452180307,[320332741, 6901597, 203977, 22153, 12553, 9241, 9157, 8053, 5323, 4597, 1933, 1213, 1153, 373])

theorem psf13_t01713 : pnxDone false psf13_k01713 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k01714 : PnxKey :=
  (2,303613574,15,6289116092222062564342892259055580506214539323000091403582914432073728,6289116089216392996563900963401456223591644498535187530671568851596379,[303613573, 6901597, 203977, 22153, 12553, 9241, 9157, 8053, 5323, 4597, 3001, 1933, 1213, 1153, 373])

theorem psf13_t01714 : pnxDone false psf13_k01714 = true :=
  by
    apply pyt_done (pnx_cons psf13_t01694 (pnx_cons psf13_t01695 (pnx_cons psf13_t01696 (pnx_cons psf13_t01697 (pnx_cons psf13_t01698 (pnx_cons psf13_t01699 (pnx_cons psf13_t01700 (pnx_nil false))))))))
    decide +kernel

def psf13_k01715 : PnxKey :=
  (2,273443174,15,4912541208243784996040408765257770969701815304453533717555210878976,4912541207681252519622530528488039718127185005185598205167888592843,[273443173, 6901597, 203977, 22153, 12553, 9241, 9157, 8053, 5323, 4597, 3001, 1933, 1213, 373])

theorem psf13_t01715 : pnxDone false psf13_k01715 = true :=
  by
    apply pyt_done (pnx_cons psf13_t01652 (pnx_cons psf13_t01653 (pnx_cons psf13_t01654 (pnx_cons psf13_t01655 (pnx_cons psf13_t01656 (pnx_cons psf13_t01657 (pnx_cons psf13_t01658 (pnx_cons psf13_t01659 (pnx_cons psf13_t01660 (pnx_cons psf13_t01661 (pnx_cons psf13_t01662 (pnx_cons psf13_t01663 (pnx_cons psf13_t01664 (pnx_cons psf13_t01665 (pnx_cons psf13_t01666 (pnx_cons psf13_t01667 (pnx_cons psf13_t01668 (pnx_cons psf13_t01669 (pnx_cons psf13_t01670 (pnx_cons psf13_t01671 (pnx_cons psf13_t01672 (pnx_cons psf13_t01673 (pnx_cons psf13_t01674 (pnx_cons psf13_t01675 (pnx_cons psf13_t01676 (pnx_cons psf13_t01677 (pnx_cons psf13_t01678 (pnx_nil false))))))))))))))))))))))))))))
    decide +kernel

def psf13_k01716 : PnxKey :=
  (2,303613274,15,1181497253044953902846993608349939443301528143532292892561308123136,1181497252480301238896557975205984236005272343019321087318859281823,[303613273, 6901597, 203977, 22153, 12553, 9241, 9157, 8053, 4597, 3001, 1933, 1213, 1153, 373])

theorem psf13_t01716 : pnxDone false psf13_k01716 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k01717 : PnxKey :=
  (2,276434114,15,1908068970366056718207058275322675467376571599690723027452892807168,1908068970072065435669510525055647671997434282493806631321038673969,[276434113, 6901597, 203977, 22153, 12553, 9241, 9157, 8053, 5323, 4597, 1933, 1213, 1153, 373])

theorem psf13_t01717 : pnxDone false psf13_k01717 = true :=
  by
    apply pyt_done (pnx_cons psf13_t01679 (pnx_cons psf13_t01680 (pnx_cons psf13_t01681 (pnx_cons psf13_t01682 (pnx_cons psf13_t01683 (pnx_cons psf13_t01684 (pnx_cons psf13_t01685 (pnx_cons psf13_t01686 (pnx_cons psf13_t01687 (pnx_cons psf13_t01688 (pnx_cons psf13_t01689 (pnx_cons psf13_t01690 (pnx_cons psf13_t01691 (pnx_cons psf13_t01692 (pnx_cons psf13_t01693 (pnx_nil false))))))))))))))))
    decide +kernel

#print axioms psf13_t01713
#print axioms psf13_t01714
#print axioms psf13_t01715
#print axioms psf13_t01716
#print axioms psf13_t01717

end FiveSeedForest
