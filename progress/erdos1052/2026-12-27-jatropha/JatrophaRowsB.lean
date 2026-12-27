import JatrophaTree

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

set_option maxHeartbeats 48000000

theorem jtr_h13_57344 : jtrTree 13 36 15 57344=false :=
  by decide +kernel

theorem jtr_h13_114690 : jtrTree 13 35 16 114690=false :=
  by decide +kernel

theorem jtr_h13_114691 : jtrTree 13 35 16 114691=false :=
  by decide +kernel

theorem jtr_h13_57345 : jtrTree 13 36 15 57345=false :=
  jtr_split (k:=15) (p:=57345) (s:=35) (by decide) (by decide +kernel) jtr_h13_114690 jtr_h13_114691

theorem jtr_h13_28672 : jtrTree 13 37 14 28672=false :=
  jtr_split (k:=14) (p:=28672) (s:=36) (by decide) (by decide +kernel) jtr_h13_57344 jtr_h13_57345

theorem jtr_h13_28673 : jtrTree 13 37 14 28673=false :=
  by decide +kernel

theorem jtr_h13_14336 : jtrTree 13 38 13 14336=false :=
  jtr_split (k:=13) (p:=14336) (s:=37) (by decide) (by decide +kernel) jtr_h13_28672 jtr_h13_28673

theorem jtr_h13_14337 : jtrTree 13 38 13 14337=false :=
  by decide +kernel

theorem jtr_h13_7168 : jtrTree 13 39 12 7168=false :=
  jtr_split (k:=12) (p:=7168) (s:=38) (by decide) (by decide +kernel) jtr_h13_14336 jtr_h13_14337

theorem jtr_h13_7169 : jtrTree 13 39 12 7169=false :=
  by decide +kernel

theorem jtr_h13_3584 : jtrTree 13 40 11 3584=false :=
  jtr_split (k:=11) (p:=3584) (s:=39) (by decide) (by decide +kernel) jtr_h13_7168 jtr_h13_7169

theorem jtr_h13_3585 : jtrTree 13 40 11 3585=false :=
  by decide +kernel

theorem jtr_h13_1792 : jtrTree 13 41 10 1792=false :=
  jtr_split (k:=10) (p:=1792) (s:=40) (by decide) (by decide +kernel) jtr_h13_3584 jtr_h13_3585

theorem jtr_h13_1793 : jtrTree 13 41 10 1793=false :=
  by decide +kernel

theorem jtr_h13_896 : jtrTree 13 42 9 896=false :=
  jtr_split (k:=9) (p:=896) (s:=41) (by decide) (by decide +kernel) jtr_h13_1792 jtr_h13_1793

theorem jtr_h13_897 : jtrTree 13 42 9 897=false :=
  by decide +kernel

theorem jtr_h13_448 : jtrTree 13 43 8 448=false :=
  jtr_split (k:=8) (p:=448) (s:=42) (by decide) (by decide +kernel) jtr_h13_896 jtr_h13_897

theorem jtr_h13_449 : jtrTree 13 43 8 449=false :=
  by decide +kernel

theorem jtr_h13_224 : jtrTree 13 44 7 224=false :=
  jtr_split (k:=7) (p:=224) (s:=43) (by decide) (by decide +kernel) jtr_h13_448 jtr_h13_449

theorem jtr_h13_115200 : jtrTree 13 35 16 115200=false :=
  by decide +kernel

theorem jtr_h13_230402 : jtrTree 13 34 17 230402=false :=
  by decide +kernel

theorem jtr_h13_230403 : jtrTree 13 34 17 230403=false :=
  by decide +kernel

theorem jtr_h13_115201 : jtrTree 13 35 16 115201=false :=
  jtr_split (k:=16) (p:=115201) (s:=34) (by decide) (by decide +kernel) jtr_h13_230402 jtr_h13_230403

theorem jtr_h13_57600 : jtrTree 13 36 15 57600=false :=
  jtr_split (k:=15) (p:=57600) (s:=35) (by decide) (by decide +kernel) jtr_h13_115200 jtr_h13_115201

theorem jtr_h13_57601 : jtrTree 13 36 15 57601=false :=
  by decide +kernel

theorem jtr_h13_28800 : jtrTree 13 37 14 28800=false :=
  jtr_split (k:=14) (p:=28800) (s:=36) (by decide) (by decide +kernel) jtr_h13_57600 jtr_h13_57601

theorem jtr_h13_28801 : jtrTree 13 37 14 28801=false :=
  by decide +kernel

theorem jtr_h13_14400 : jtrTree 13 38 13 14400=false :=
  jtr_split (k:=13) (p:=14400) (s:=37) (by decide) (by decide +kernel) jtr_h13_28800 jtr_h13_28801

theorem jtr_h13_14401 : jtrTree 13 38 13 14401=false :=
  by decide +kernel

theorem jtr_h13_7200 : jtrTree 13 39 12 7200=false :=
  jtr_split (k:=12) (p:=7200) (s:=38) (by decide) (by decide +kernel) jtr_h13_14400 jtr_h13_14401

theorem jtr_h13_7201 : jtrTree 13 39 12 7201=false :=
  by decide +kernel

theorem jtr_h13_3600 : jtrTree 13 40 11 3600=false :=
  jtr_split (k:=11) (p:=3600) (s:=39) (by decide) (by decide +kernel) jtr_h13_7200 jtr_h13_7201

theorem jtr_h13_3601 : jtrTree 13 40 11 3601=false :=
  by decide +kernel

theorem jtr_h13_1800 : jtrTree 13 41 10 1800=false :=
  jtr_split (k:=10) (p:=1800) (s:=40) (by decide) (by decide +kernel) jtr_h13_3600 jtr_h13_3601

theorem jtr_h13_1801 : jtrTree 13 41 10 1801=false :=
  by decide +kernel

theorem jtr_h13_900 : jtrTree 13 42 9 900=false :=
  jtr_split (k:=9) (p:=900) (s:=41) (by decide) (by decide +kernel) jtr_h13_1800 jtr_h13_1801

theorem jtr_h13_901 : jtrTree 13 42 9 901=false :=
  by decide +kernel

theorem jtr_h13_450 : jtrTree 13 43 8 450=false :=
  jtr_split (k:=8) (p:=450) (s:=42) (by decide) (by decide +kernel) jtr_h13_900 jtr_h13_901

theorem jtr_h13_14432 : jtrTree 13 38 13 14432=false :=
  by decide +kernel

theorem jtr_h13_461856 : jtrTree 13 33 18 461856=false :=
  by decide +kernel

theorem jtr_h13_461857 : jtrTree 13 33 18 461857=false :=
  by decide +kernel

theorem jtr_h13_230928 : jtrTree 13 34 17 230928=false :=
  jtr_split (k:=17) (p:=230928) (s:=33) (by decide) (by decide +kernel) jtr_h13_461856 jtr_h13_461857

theorem jtr_h13_230929 : jtrTree 13 34 17 230929=false :=
  by decide +kernel

theorem jtr_h13_115464 : jtrTree 13 35 16 115464=false :=
  jtr_split (k:=16) (p:=115464) (s:=34) (by decide) (by decide +kernel) jtr_h13_230928 jtr_h13_230929

theorem jtr_h13_115465 : jtrTree 13 35 16 115465=false :=
  by decide +kernel

theorem jtr_h13_57732 : jtrTree 13 36 15 57732=false :=
  jtr_split (k:=15) (p:=57732) (s:=35) (by decide) (by decide +kernel) jtr_h13_115464 jtr_h13_115465

theorem jtr_h13_57733 : jtrTree 13 36 15 57733=false :=
  by decide +kernel

theorem jtr_h13_28866 : jtrTree 13 37 14 28866=false :=
  jtr_split (k:=14) (p:=28866) (s:=36) (by decide) (by decide +kernel) jtr_h13_57732 jtr_h13_57733

theorem jtr_h13_57734 : jtrTree 13 36 15 57734=false :=
  by decide +kernel

theorem jtr_h13_115470 : jtrTree 13 35 16 115470=false :=
  by decide +kernel

theorem jtr_h13_230942 : jtrTree 13 34 17 230942=false :=
  by decide +kernel

theorem jtr_h13_230943 : jtrTree 13 34 17 230943=false :=
  by decide +kernel

theorem jtr_h13_115471 : jtrTree 13 35 16 115471=false :=
  jtr_split (k:=16) (p:=115471) (s:=34) (by decide) (by decide +kernel) jtr_h13_230942 jtr_h13_230943

theorem jtr_h13_57735 : jtrTree 13 36 15 57735=false :=
  jtr_split (k:=15) (p:=57735) (s:=35) (by decide) (by decide +kernel) jtr_h13_115470 jtr_h13_115471

theorem jtr_h13_28867 : jtrTree 13 37 14 28867=false :=
  jtr_split (k:=14) (p:=28867) (s:=36) (by decide) (by decide +kernel) jtr_h13_57734 jtr_h13_57735

theorem jtr_h13_14433 : jtrTree 13 38 13 14433=false :=
  jtr_split (k:=13) (p:=14433) (s:=37) (by decide) (by decide +kernel) jtr_h13_28866 jtr_h13_28867

theorem jtr_h13_7216 : jtrTree 13 39 12 7216=false :=
  jtr_split (k:=12) (p:=7216) (s:=38) (by decide) (by decide +kernel) jtr_h13_14432 jtr_h13_14433

theorem jtr_h13_7217 : jtrTree 13 39 12 7217=false :=
  by decide +kernel

theorem jtr_h13_3608 : jtrTree 13 40 11 3608=false :=
  jtr_split (k:=11) (p:=3608) (s:=39) (by decide) (by decide +kernel) jtr_h13_7216 jtr_h13_7217

theorem jtr_h13_3609 : jtrTree 13 40 11 3609=false :=
  by decide +kernel

theorem jtr_h13_1804 : jtrTree 13 41 10 1804=false :=
  jtr_split (k:=10) (p:=1804) (s:=40) (by decide) (by decide +kernel) jtr_h13_3608 jtr_h13_3609

theorem jtr_h13_1805 : jtrTree 13 41 10 1805=false :=
  by decide +kernel

theorem jtr_h13_902 : jtrTree 13 42 9 902=false :=
  jtr_split (k:=9) (p:=902) (s:=41) (by decide) (by decide +kernel) jtr_h13_1804 jtr_h13_1805

theorem jtr_h13_903 : jtrTree 13 42 9 903=false :=
  by decide +kernel

theorem jtr_h13_451 : jtrTree 13 43 8 451=false :=
  jtr_split (k:=8) (p:=451) (s:=42) (by decide) (by decide +kernel) jtr_h13_902 jtr_h13_903

theorem jtr_h13_225 : jtrTree 13 44 7 225=false :=
  jtr_split (k:=7) (p:=225) (s:=43) (by decide) (by decide +kernel) jtr_h13_450 jtr_h13_451

theorem jtr_h13_112 : jtrTree 13 45 6 112=false :=
  jtr_split (k:=6) (p:=112) (s:=44) (by decide) (by decide +kernel) jtr_h13_224 jtr_h13_225

theorem jtr_h13_113 : jtrTree 13 45 6 113=false :=
  by decide +kernel

theorem jtr_h13_56 : jtrTree 13 46 5 56=false :=
  jtr_split (k:=5) (p:=56) (s:=45) (by decide) (by decide +kernel) jtr_h13_112 jtr_h13_113

theorem jtr_h13_57 : jtrTree 13 46 5 57=false :=
  by decide +kernel

theorem jtr_h13_28 : jtrTree 13 47 4 28=false :=
  jtr_split (k:=4) (p:=28) (s:=46) (by decide) (by decide +kernel) jtr_h13_56 jtr_h13_57

theorem jtr_h13_29 : jtrTree 13 47 4 29=false :=
  by decide +kernel

theorem jtr_h13_14 : jtrTree 13 48 3 14=false :=
  jtr_split (k:=3) (p:=14) (s:=47) (by decide) (by decide +kernel) jtr_h13_28 jtr_h13_29

theorem jtr_h13_122880 : jtrTree 13 35 16 122880=false :=
  by decide +kernel

theorem jtr_h13_122881 : jtrTree 13 35 16 122881=false :=
  by decide +kernel

theorem jtr_h13_61440 : jtrTree 13 36 15 61440=false :=
  jtr_split (k:=15) (p:=61440) (s:=35) (by decide) (by decide +kernel) jtr_h13_122880 jtr_h13_122881

theorem jtr_h13_61441 : jtrTree 13 36 15 61441=false :=
  by decide +kernel

theorem jtr_h13_30720 : jtrTree 13 37 14 30720=false :=
  jtr_split (k:=14) (p:=30720) (s:=36) (by decide) (by decide +kernel) jtr_h13_61440 jtr_h13_61441

theorem jtr_h13_30721 : jtrTree 13 37 14 30721=false :=
  by decide +kernel

theorem jtr_h13_15360 : jtrTree 13 38 13 15360=false :=
  jtr_split (k:=13) (p:=15360) (s:=37) (by decide) (by decide +kernel) jtr_h13_30720 jtr_h13_30721

theorem jtr_h13_15361 : jtrTree 13 38 13 15361=false :=
  by decide +kernel

theorem jtr_h13_7680 : jtrTree 13 39 12 7680=false :=
  jtr_split (k:=12) (p:=7680) (s:=38) (by decide) (by decide +kernel) jtr_h13_15360 jtr_h13_15361

theorem jtr_h13_7681 : jtrTree 13 39 12 7681=false :=
  by decide +kernel

theorem jtr_h13_3840 : jtrTree 13 40 11 3840=false :=
  jtr_split (k:=11) (p:=3840) (s:=39) (by decide) (by decide +kernel) jtr_h13_7680 jtr_h13_7681

theorem jtr_h13_3841 : jtrTree 13 40 11 3841=false :=
  by decide +kernel

theorem jtr_h13_1920 : jtrTree 13 41 10 1920=false :=
  jtr_split (k:=10) (p:=1920) (s:=40) (by decide) (by decide +kernel) jtr_h13_3840 jtr_h13_3841

theorem jtr_h13_1921 : jtrTree 13 41 10 1921=false :=
  by decide +kernel

theorem jtr_h13_960 : jtrTree 13 42 9 960=false :=
  jtr_split (k:=9) (p:=960) (s:=41) (by decide) (by decide +kernel) jtr_h13_1920 jtr_h13_1921

theorem jtr_h13_961 : jtrTree 13 42 9 961=false :=
  by decide +kernel

theorem jtr_h13_480 : jtrTree 13 43 8 480=false :=
  jtr_split (k:=8) (p:=480) (s:=42) (by decide) (by decide +kernel) jtr_h13_960 jtr_h13_961

theorem jtr_h13_246272 : jtrTree 13 34 17 246272=false :=
  by decide +kernel

theorem jtr_h13_492546 : jtrTree 13 33 18 492546=false :=
  by decide +kernel

theorem jtr_h13_985094 : jtrTree 13 32 19 985094=false :=
  by decide +kernel

theorem jtr_h13_985095 : jtrTree 13 32 19 985095=false :=
  by decide +kernel

theorem jtr_h13_492547 : jtrTree 13 33 18 492547=false :=
  jtr_split (k:=18) (p:=492547) (s:=32) (by decide) (by decide +kernel) jtr_h13_985094 jtr_h13_985095

theorem jtr_h13_246273 : jtrTree 13 34 17 246273=false :=
  jtr_split (k:=17) (p:=246273) (s:=33) (by decide) (by decide +kernel) jtr_h13_492546 jtr_h13_492547

theorem jtr_h13_123136 : jtrTree 13 35 16 123136=false :=
  jtr_split (k:=16) (p:=123136) (s:=34) (by decide) (by decide +kernel) jtr_h13_246272 jtr_h13_246273

theorem jtr_h13_123137 : jtrTree 13 35 16 123137=false :=
  by decide +kernel

theorem jtr_h13_61568 : jtrTree 13 36 15 61568=false :=
  jtr_split (k:=15) (p:=61568) (s:=35) (by decide) (by decide +kernel) jtr_h13_123136 jtr_h13_123137

theorem jtr_h13_61569 : jtrTree 13 36 15 61569=false :=
  by decide +kernel

theorem jtr_h13_30784 : jtrTree 13 37 14 30784=false :=
  jtr_split (k:=14) (p:=30784) (s:=36) (by decide) (by decide +kernel) jtr_h13_61568 jtr_h13_61569

theorem jtr_h13_30785 : jtrTree 13 37 14 30785=false :=
  by decide +kernel

theorem jtr_h13_15392 : jtrTree 13 38 13 15392=false :=
  jtr_split (k:=13) (p:=15392) (s:=37) (by decide) (by decide +kernel) jtr_h13_30784 jtr_h13_30785

theorem jtr_h13_492576 : jtrTree 13 33 18 492576=false :=
  by decide +kernel

theorem jtr_h13_492577 : jtrTree 13 33 18 492577=false :=
  by decide +kernel

theorem jtr_h13_246288 : jtrTree 13 34 17 246288=false :=
  jtr_split (k:=17) (p:=246288) (s:=33) (by decide) (by decide +kernel) jtr_h13_492576 jtr_h13_492577

theorem jtr_h13_246289 : jtrTree 13 34 17 246289=false :=
  by decide +kernel

theorem jtr_h13_123144 : jtrTree 13 35 16 123144=false :=
  jtr_split (k:=16) (p:=123144) (s:=34) (by decide) (by decide +kernel) jtr_h13_246288 jtr_h13_246289

theorem jtr_h13_123145 : jtrTree 13 35 16 123145=false :=
  by decide +kernel

theorem jtr_h13_61572 : jtrTree 13 36 15 61572=false :=
  jtr_split (k:=15) (p:=61572) (s:=35) (by decide) (by decide +kernel) jtr_h13_123144 jtr_h13_123145

theorem jtr_h13_61573 : jtrTree 13 36 15 61573=false :=
  by decide +kernel

theorem jtr_h13_30786 : jtrTree 13 37 14 30786=false :=
  jtr_split (k:=14) (p:=30786) (s:=36) (by decide) (by decide +kernel) jtr_h13_61572 jtr_h13_61573

theorem jtr_h13_30787 : jtrTree 13 37 14 30787=false :=
  by decide +kernel

theorem jtr_h13_15393 : jtrTree 13 38 13 15393=false :=
  jtr_split (k:=13) (p:=15393) (s:=37) (by decide) (by decide +kernel) jtr_h13_30786 jtr_h13_30787

theorem jtr_h13_7696 : jtrTree 13 39 12 7696=false :=
  jtr_split (k:=12) (p:=7696) (s:=38) (by decide) (by decide +kernel) jtr_h13_15392 jtr_h13_15393

theorem jtr_h13_7697 : jtrTree 13 39 12 7697=false :=
  by decide +kernel

theorem jtr_h13_3848 : jtrTree 13 40 11 3848=false :=
  jtr_split (k:=11) (p:=3848) (s:=39) (by decide) (by decide +kernel) jtr_h13_7696 jtr_h13_7697

theorem jtr_h13_3849 : jtrTree 13 40 11 3849=false :=
  by decide +kernel

theorem jtr_h13_1924 : jtrTree 13 41 10 1924=false :=
  jtr_split (k:=10) (p:=1924) (s:=40) (by decide) (by decide +kernel) jtr_h13_3848 jtr_h13_3849

theorem jtr_h13_1925 : jtrTree 13 41 10 1925=false :=
  by decide +kernel

theorem jtr_h13_962 : jtrTree 13 42 9 962=false :=
  jtr_split (k:=9) (p:=962) (s:=41) (by decide) (by decide +kernel) jtr_h13_1924 jtr_h13_1925

theorem jtr_h13_30816 : jtrTree 13 37 14 30816=false :=
  by decide +kernel

theorem jtr_h13_61634 : jtrTree 13 36 15 61634=false :=
  by decide +kernel

theorem jtr_h13_123270 : jtrTree 13 35 16 123270=false :=
  by decide +kernel

theorem jtr_h13_246542 : jtrTree 13 34 17 246542=false :=
  by decide +kernel

theorem jtr_h13_246543 : jtrTree 13 34 17 246543=false :=
  by decide +kernel

theorem jtr_h13_123271 : jtrTree 13 35 16 123271=false :=
  jtr_split (k:=16) (p:=123271) (s:=34) (by decide) (by decide +kernel) jtr_h13_246542 jtr_h13_246543

theorem jtr_h13_61635 : jtrTree 13 36 15 61635=false :=
  jtr_split (k:=15) (p:=61635) (s:=35) (by decide) (by decide +kernel) jtr_h13_123270 jtr_h13_123271

theorem jtr_h13_30817 : jtrTree 13 37 14 30817=false :=
  jtr_split (k:=14) (p:=30817) (s:=36) (by decide) (by decide +kernel) jtr_h13_61634 jtr_h13_61635

theorem jtr_h13_15408 : jtrTree 13 38 13 15408=false :=
  jtr_split (k:=13) (p:=15408) (s:=37) (by decide) (by decide +kernel) jtr_h13_30816 jtr_h13_30817

theorem jtr_h13_15409 : jtrTree 13 38 13 15409=false :=
  by decide +kernel

theorem jtr_h13_7704 : jtrTree 13 39 12 7704=false :=
  jtr_split (k:=12) (p:=7704) (s:=38) (by decide) (by decide +kernel) jtr_h13_15408 jtr_h13_15409

theorem jtr_h13_7705 : jtrTree 13 39 12 7705=false :=
  by decide +kernel

theorem jtr_h13_3852 : jtrTree 13 40 11 3852=false :=
  jtr_split (k:=11) (p:=3852) (s:=39) (by decide) (by decide +kernel) jtr_h13_7704 jtr_h13_7705

theorem jtr_h13_3853 : jtrTree 13 40 11 3853=false :=
  by decide +kernel

theorem jtr_h13_1926 : jtrTree 13 41 10 1926=false :=
  jtr_split (k:=10) (p:=1926) (s:=40) (by decide) (by decide +kernel) jtr_h13_3852 jtr_h13_3853

theorem jtr_h13_1927 : jtrTree 13 41 10 1927=false :=
  by decide +kernel

theorem jtr_h13_963 : jtrTree 13 42 9 963=false :=
  jtr_split (k:=9) (p:=963) (s:=41) (by decide) (by decide +kernel) jtr_h13_1926 jtr_h13_1927

theorem jtr_h13_481 : jtrTree 13 43 8 481=false :=
  jtr_split (k:=8) (p:=481) (s:=42) (by decide) (by decide +kernel) jtr_h13_962 jtr_h13_963

theorem jtr_h13_240 : jtrTree 13 44 7 240=false :=
  jtr_split (k:=7) (p:=240) (s:=43) (by decide) (by decide +kernel) jtr_h13_480 jtr_h13_481

theorem jtr_h13_241 : jtrTree 13 44 7 241=false :=
  by decide +kernel

theorem jtr_h13_120 : jtrTree 13 45 6 120=false :=
  jtr_split (k:=6) (p:=120) (s:=44) (by decide) (by decide +kernel) jtr_h13_240 jtr_h13_241

theorem jtr_h13_121 : jtrTree 13 45 6 121=false :=
  by decide +kernel

theorem jtr_h13_60 : jtrTree 13 46 5 60=false :=
  jtr_split (k:=5) (p:=60) (s:=45) (by decide) (by decide +kernel) jtr_h13_120 jtr_h13_121

theorem jtr_h13_61 : jtrTree 13 46 5 61=false :=
  by decide +kernel

theorem jtr_h13_30 : jtrTree 13 47 4 30=false :=
  jtr_split (k:=4) (p:=30) (s:=46) (by decide) (by decide +kernel) jtr_h13_60 jtr_h13_61

theorem jtr_h13_992 : jtrTree 13 42 9 992=false :=
  by decide +kernel

theorem jtr_h13_1986 : jtrTree 13 41 10 1986=false :=
  by decide +kernel

theorem jtr_h13_63584 : jtrTree 13 36 15 63584=false :=
  by decide +kernel

theorem jtr_h13_63585 : jtrTree 13 36 15 63585=false :=
  by decide +kernel

theorem jtr_h13_31792 : jtrTree 13 37 14 31792=false :=
  jtr_split (k:=14) (p:=31792) (s:=36) (by decide) (by decide +kernel) jtr_h13_63584 jtr_h13_63585

theorem jtr_h13_31793 : jtrTree 13 37 14 31793=false :=
  by decide +kernel

theorem jtr_h13_15896 : jtrTree 13 38 13 15896=false :=
  jtr_split (k:=13) (p:=15896) (s:=37) (by decide) (by decide +kernel) jtr_h13_31792 jtr_h13_31793

theorem jtr_h13_15897 : jtrTree 13 38 13 15897=false :=
  by decide +kernel

theorem jtr_h13_7948 : jtrTree 13 39 12 7948=false :=
  jtr_split (k:=12) (p:=7948) (s:=38) (by decide) (by decide +kernel) jtr_h13_15896 jtr_h13_15897

theorem jtr_h13_7949 : jtrTree 13 39 12 7949=false :=
  by decide +kernel

theorem jtr_h13_3974 : jtrTree 13 40 11 3974=false :=
  jtr_split (k:=11) (p:=3974) (s:=39) (by decide) (by decide +kernel) jtr_h13_7948 jtr_h13_7949

theorem jtr_h13_7950 : jtrTree 13 39 12 7950=false :=
  by decide +kernel

theorem jtr_h13_7951 : jtrTree 13 39 12 7951=false :=
  by decide +kernel

theorem jtr_h13_3975 : jtrTree 13 40 11 3975=false :=
  jtr_split (k:=11) (p:=3975) (s:=39) (by decide) (by decide +kernel) jtr_h13_7950 jtr_h13_7951

theorem jtr_h13_1987 : jtrTree 13 41 10 1987=false :=
  jtr_split (k:=10) (p:=1987) (s:=40) (by decide) (by decide +kernel) jtr_h13_3974 jtr_h13_3975

theorem jtr_h13_993 : jtrTree 13 42 9 993=false :=
  jtr_split (k:=9) (p:=993) (s:=41) (by decide) (by decide +kernel) jtr_h13_1986 jtr_h13_1987

theorem jtr_h13_496 : jtrTree 13 43 8 496=false :=
  jtr_split (k:=8) (p:=496) (s:=42) (by decide) (by decide +kernel) jtr_h13_992 jtr_h13_993

theorem jtr_h13_497 : jtrTree 13 43 8 497=false :=
  by decide +kernel

theorem jtr_h13_248 : jtrTree 13 44 7 248=false :=
  jtr_split (k:=7) (p:=248) (s:=43) (by decide) (by decide +kernel) jtr_h13_496 jtr_h13_497

theorem jtr_h13_249 : jtrTree 13 44 7 249=false :=
  by decide +kernel

theorem jtr_h13_124 : jtrTree 13 45 6 124=false :=
  jtr_split (k:=6) (p:=124) (s:=44) (by decide) (by decide +kernel) jtr_h13_248 jtr_h13_249

theorem jtr_h13_125 : jtrTree 13 45 6 125=false :=
  by decide +kernel

theorem jtr_h13_62 : jtrTree 13 46 5 62=false :=
  jtr_split (k:=5) (p:=62) (s:=45) (by decide) (by decide +kernel) jtr_h13_124 jtr_h13_125

theorem jtr_h13_63 : jtrTree 13 46 5 63=false :=
  by decide +kernel

theorem jtr_h13_31 : jtrTree 13 47 4 31=false :=
  jtr_split (k:=4) (p:=31) (s:=46) (by decide) (by decide +kernel) jtr_h13_62 jtr_h13_63

theorem jtr_h13_15 : jtrTree 13 48 3 15=false :=
  jtr_split (k:=3) (p:=15) (s:=47) (by decide) (by decide +kernel) jtr_h13_30 jtr_h13_31

theorem jtr_h13_7 : jtrTree 13 49 2 7=false :=
  jtr_split (k:=2) (p:=7) (s:=48) (by decide) (by decide +kernel) jtr_h13_14 jtr_h13_15

#print axioms jtr_h13_57344
#print axioms jtr_h13_114690
#print axioms jtr_h13_114691
#print axioms jtr_h13_57345
#print axioms jtr_h13_28672
#print axioms jtr_h13_28673
#print axioms jtr_h13_14336
#print axioms jtr_h13_14337
#print axioms jtr_h13_7168
#print axioms jtr_h13_7169
#print axioms jtr_h13_3584
#print axioms jtr_h13_3585
#print axioms jtr_h13_1792
#print axioms jtr_h13_1793
#print axioms jtr_h13_896
#print axioms jtr_h13_897
#print axioms jtr_h13_448
#print axioms jtr_h13_449
#print axioms jtr_h13_224
#print axioms jtr_h13_115200
#print axioms jtr_h13_230402
#print axioms jtr_h13_230403
#print axioms jtr_h13_115201
#print axioms jtr_h13_57600
#print axioms jtr_h13_57601
#print axioms jtr_h13_28800
#print axioms jtr_h13_28801
#print axioms jtr_h13_14400
#print axioms jtr_h13_14401
#print axioms jtr_h13_7200
#print axioms jtr_h13_7201
#print axioms jtr_h13_3600
#print axioms jtr_h13_3601
#print axioms jtr_h13_1800
#print axioms jtr_h13_1801
#print axioms jtr_h13_900
#print axioms jtr_h13_901
#print axioms jtr_h13_450
#print axioms jtr_h13_14432
#print axioms jtr_h13_461856
#print axioms jtr_h13_461857
#print axioms jtr_h13_230928
#print axioms jtr_h13_230929
#print axioms jtr_h13_115464
#print axioms jtr_h13_115465
#print axioms jtr_h13_57732
#print axioms jtr_h13_57733
#print axioms jtr_h13_28866
#print axioms jtr_h13_57734
#print axioms jtr_h13_115470
#print axioms jtr_h13_230942
#print axioms jtr_h13_230943
#print axioms jtr_h13_115471
#print axioms jtr_h13_57735
#print axioms jtr_h13_28867
#print axioms jtr_h13_14433
#print axioms jtr_h13_7216
#print axioms jtr_h13_7217
#print axioms jtr_h13_3608
#print axioms jtr_h13_3609
#print axioms jtr_h13_1804
#print axioms jtr_h13_1805
#print axioms jtr_h13_902
#print axioms jtr_h13_903
#print axioms jtr_h13_451
#print axioms jtr_h13_225
#print axioms jtr_h13_112
#print axioms jtr_h13_113
#print axioms jtr_h13_56
#print axioms jtr_h13_57
#print axioms jtr_h13_28
#print axioms jtr_h13_29
#print axioms jtr_h13_14
#print axioms jtr_h13_122880
#print axioms jtr_h13_122881
#print axioms jtr_h13_61440
#print axioms jtr_h13_61441
#print axioms jtr_h13_30720
#print axioms jtr_h13_30721
#print axioms jtr_h13_15360
#print axioms jtr_h13_15361
#print axioms jtr_h13_7680
#print axioms jtr_h13_7681
#print axioms jtr_h13_3840
#print axioms jtr_h13_3841
#print axioms jtr_h13_1920
#print axioms jtr_h13_1921
#print axioms jtr_h13_960
#print axioms jtr_h13_961
#print axioms jtr_h13_480
#print axioms jtr_h13_246272
#print axioms jtr_h13_492546
#print axioms jtr_h13_985094
#print axioms jtr_h13_985095
#print axioms jtr_h13_492547
#print axioms jtr_h13_246273
#print axioms jtr_h13_123136
#print axioms jtr_h13_123137
#print axioms jtr_h13_61568
#print axioms jtr_h13_61569
#print axioms jtr_h13_30784
#print axioms jtr_h13_30785
#print axioms jtr_h13_15392
#print axioms jtr_h13_492576
#print axioms jtr_h13_492577
#print axioms jtr_h13_246288
#print axioms jtr_h13_246289
#print axioms jtr_h13_123144
#print axioms jtr_h13_123145
#print axioms jtr_h13_61572
#print axioms jtr_h13_61573
#print axioms jtr_h13_30786
#print axioms jtr_h13_30787
#print axioms jtr_h13_15393
#print axioms jtr_h13_7696
#print axioms jtr_h13_7697
#print axioms jtr_h13_3848
#print axioms jtr_h13_3849
#print axioms jtr_h13_1924
#print axioms jtr_h13_1925
#print axioms jtr_h13_962
#print axioms jtr_h13_30816
#print axioms jtr_h13_61634
#print axioms jtr_h13_123270
#print axioms jtr_h13_246542
#print axioms jtr_h13_246543
#print axioms jtr_h13_123271
#print axioms jtr_h13_61635
#print axioms jtr_h13_30817
#print axioms jtr_h13_15408
#print axioms jtr_h13_15409
#print axioms jtr_h13_7704
#print axioms jtr_h13_7705
#print axioms jtr_h13_3852
#print axioms jtr_h13_3853
#print axioms jtr_h13_1926
#print axioms jtr_h13_1927
#print axioms jtr_h13_963
#print axioms jtr_h13_481
#print axioms jtr_h13_240
#print axioms jtr_h13_241
#print axioms jtr_h13_120
#print axioms jtr_h13_121
#print axioms jtr_h13_60
#print axioms jtr_h13_61
#print axioms jtr_h13_30
#print axioms jtr_h13_992
#print axioms jtr_h13_1986
#print axioms jtr_h13_63584
#print axioms jtr_h13_63585
#print axioms jtr_h13_31792
#print axioms jtr_h13_31793
#print axioms jtr_h13_15896
#print axioms jtr_h13_15897
#print axioms jtr_h13_7948
#print axioms jtr_h13_7949
#print axioms jtr_h13_3974
#print axioms jtr_h13_7950
#print axioms jtr_h13_7951
#print axioms jtr_h13_3975
#print axioms jtr_h13_1987
#print axioms jtr_h13_993
#print axioms jtr_h13_496
#print axioms jtr_h13_497
#print axioms jtr_h13_248
#print axioms jtr_h13_249
#print axioms jtr_h13_124
#print axioms jtr_h13_125
#print axioms jtr_h13_62
#print axioms jtr_h13_63
#print axioms jtr_h13_31
#print axioms jtr_h13_15
#print axioms jtr_h13_7

end FiveSeedForest
