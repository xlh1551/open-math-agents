import FiveBroadUniversal
import FiveSideSmoothAll
import FiveNoFiveListBudget
import FiveForced53M211High
import FiveForced53M241High
import FiveForced53M271High
namespace FiveForced53M313High
open FiveNoFive Finset
set_option maxHeartbeats 18000000
set_option maxRecDepth 50000
private def cells : List Cell := [⟨3,0,[3]⟩,
⟨7,0,[7]⟩,
⟨13,7,[13]⟩,
⟨31,0,[31]⟩,
⟨37,0,[37]⟩,
⟨43,0,[43]⟩,
⟨61,31,[61]⟩,
⟨67,0,[67]⟩,
⟨73,37,[73]⟩,
⟨103,13,[103]⟩,
⟨127,0,[127]⟩,
⟨151,0,[151]⟩,
⟨157,0,[157]⟩,
⟨211,0,[211]⟩,
⟨241,0,[241]⟩,
⟨271,0,[271]⟩,
⟨373,0,[373]⟩,
⟨421,211,[421,8017,9283,14347,51061,53593,102967,128287]⟩,
⟨487,61,[487,1951,2683,15493,20983,25741,29401,31231,35257,37087,42943,44041,51361,70393,117973]⟩,
⟨541,271,[541,11923,18427,34687,65581,85093,130621]⟩,
⟨577,0,[577]⟩,
⟨607,0,[607]⟩,
⟨631,0,[631]⟩,
⟨823,103,[823,13183,16273,18127,26161,50263,55207,76837,118861,120097]⟩,
⟨967,0,[967]⟩,
⟨1087,0,[1087]⟩,
⟨1153,577,[1153,122323]⟩,
⟨1213,607,[1213,19423,128683]⟩,
⟨1291,0,[1291]⟩,
⟨1801,0,[1801]⟩,
⟨1933,967,[1933]⟩,
⟨2143,67,[2143,18223,20233,25057,34303,36313,65257,72493,77317,78121,110281,130783]⟩,
⟨2311,0,[2311]⟩,
⟨2887,0,[2887]⟩,
⟨3001,0,[3001]⟩,
⟨3343,0,[3343]⟩,
⟨3391,0,[3391]⟩,
⟨4027,0,[4027]⟩,
⟨4327,541,[4327,36787,69247,82231,114691]⟩,
⟨4597,0,[4597]⟩,
⟨4621,2311,[4621,73951]⟩,
⟨4663,0,[4663]⟩,
⟨4831,151,[4831,5737,10267,23857,36541,56473,87277,91807,106303,128047]⟩,
⟨5023,157,[5023,6907,27631,32341,37993,39877,42703,99223,110527]⟩,
⟨5167,0,[5167]⟩,
⟨5323,0,[5323]⟩,
⟨5503,43,[5503,6277,6793,30271,32077,52201,64327,93481,124183,128311]⟩,
⟨6781,3391,[6781,27127,128857]⟩,
⟨7207,0,[7207]⟩,
⟨8053,4027,[8053]⟩,
⟨8191,0,[8191]⟩,
⟨9157,241,[9157,58321,65551,82903,101701]⟩,
⟨9241,4621,[9241]⟩,
⟨9343,73,[9343,9781,18541,22921,25111,42193,44383,61027,70663,79423,100447,120157]⟩,
⟨9661,4831,[9661]⟩,
⟨10111,0,[10111]⟩,
⟨10333,5167,[10333]⟩,
⟨11551,0,[11551]⟩,
⟨12007,0,[12007]⟩,
⟨12553,6277,[12553]⟩,
⟨13567,0,[13567]⟩,
⟨13903,0,[13903]⟩,
⟨14173,373,[14173,16411,47743,65647]⟩,
⟨14407,1801,[14407,68437]⟩,
⟨15583,487,[15583,85711]⟩,
⟨15607,1951,[15607,85843]⟩,
⟨16033,8017,[16033]⟩,
⟨16111,0,[16111]⟩,
⟨16381,8191,[16381]⟩,
⟨16747,0,[16747]⟩,
⟨18313,9157,[18313]⟩,
⟨18481,9241,[18481]⟩,
⟨18523,421,[18523,28627,53887]⟩,
⟨20533,10267,[20533]⟩,
⟨21487,0,[21487]⟩,
⟨22153,0,[22153]⟩,
⟨23977,631,[23977,27763,95911]⟩,
⟨24007,3001,[24007]⟩,
⟨24547,0,[24547]⟩,
⟨28813,14407,[28813]⟩,
⟨32911,0,[32911]⟩,
⟨33493,16747,[33493]⟩,
⟨34543,127,[34543,47497,68071,74167,80263]⟩,
⟨45841,22921,[45841]⟩,
⟨46093,1213,[46093,82483]⟩,
⟨47713,23857,[47713]⟩,
⟨49057,1291,[49057]⟩,
⟨49927,0,[49927]⟩,
⟨50221,25111,[50221]⟩,
⟨51481,25741,[51481]⟩,
⟨52321,26161,[52321]⟩,
⟨53503,0,[53503]⟩,
⟨57037,0,[57037]⟩,
⟨64153,32077,[64153]⟩,
⟨73453,1933,[73453]⟩,
⟨74623,0,[74623]⟩,
⟨76471,0,[76471]⟩,
⟨78607,0,[78607]⟩,
⟨92383,2887,[92383]⟩,
⟨94291,2143,[94291]⟩,
⟨94993,47497,[94993]⟩,
⟨95383,11923,[95383]⟩,
⟨102121,51061,[102121]⟩,
⟨102607,0,[102607]⟩,
⟨107773,53887,[107773]⟩,
⟨113383,14173,[113383]⟩,
⟨114073,57037,[114073]⟩,
⟨115327,0,[115327]⟩,
⟨117127,0,[117127]⟩,
⟨118051,2683,[118051]⟩,
⟨122053,61027,[122053]⟩,
⟨127033,3343,[127033]⟩,
⟨130183,16273,[130183]⟩,
⟨130513,65257,[130513]⟩,
⟨131071,0,[131071]⟩]
private def allowed := cells.flatMap Cell.entries
private def owners : List (ℕ×ℕ) := [(13,103)]
private theorem mask0 : Masked broadSet allowed [313] owners false [3,7,13,31,37,43,61,67,73,103,127,151,157,211,241,271,313,373,421,487,541,571,577,607,631,823,883,967,1087,1117,1153,1213,1291,1663,1741,1801] := decode_mask [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,2,0,0,0,0,2,0,0,2,0,0,0,2,2,0] (by decide +kernel)
private theorem mask36 : Masked broadSet allowed [313] owners false [1933,1951,2053,2143,2287,2311,2503,2677,2683,2887,3001,3301,3343,3391,4027,4327,4567,4597,4621,4663,4831,4861,5023,5167,5323,5503,5737,6277,6343,6781,6793,6907,6967,7207,7591,8017] := decode_mask [0,0,2,0,2,0,313,2,0,0,0,2,0,0,0,0,571,0,0,0,0,2,0,0,0,0,0,0,2,0,0,0,2,0,2,0] (by decide +kernel)
private theorem mask72 : Masked broadSet allowed [313] owners false [8053,8191,9133,9151,9157,9241,9283,9343,9661,9697,9721,9781,10111,10267,10333,10711,10867,11551,11923,12007,12553,12583,13183,13567,13903,13933,14143,14173,14347,14407,15493,15583,15607,16033,16111,16273] := decode_mask [0,0,4567,2,0,0,0,0,0,2,4861,0,0,0,0,2,2,0,0,0,0,2,0,0,0,6967,2,0,0,0,0,0,0,0,0,0] (by decide +kernel)
private theorem mask108 : Masked broadSet allowed [313] owners false [16381,16411,16747,18127,18223,18301,18313,18427,18481,18523,18541,19423,19441,19447,20023,20233,20533,20983,21283,21397,21487,21943,22153,22921,23857,23977,24007,24547,25057,25111,25741,26161,26407,27127,27631,27763] := decode_mask [0,0,0,0,0,9151,0,0,0,0,0,0,9721,2,2503,0,0,0,313,2,0,2,0,0,0,0,0,0,0,0,0,0,3301,0,0,0] (by decide +kernel)
private theorem mask144 : Masked broadSet allowed [313] owners false [28183,28627,28813,29401,30133,30271,30367,31231,32077,32341,32911,33493,34303,34543,34687,35257,36061,36313,36541,36607,36787,37087,37993,38011,38791,38851,39877,40063,41941,42193,42703,42793,42943,43237,43783,44041] := decode_mask [2,0,0,0,2,0,2,0,0,0,0,0,0,0,0,0,2,0,0,2,0,0,0,2,2,883,0,313,313,0,0,21397,0,2,2,0] (by decide +kernel)
private theorem mask180 : Masked broadSet allowed [313] owners false [44383,45697,45841,46093,47497,47713,47743,49057,49927,50221,50263,50647,51061,51361,51481,52201,52321,52363,52813,53377,53503,53593,53887,53923,55207,55711,55717,56263,56473,57037,58321,60631,60727,60733,61027,63127] := decode_mask [0,313,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,2,26407,2,0,0,0,2,0,1741,2,2,0,0,0,2,7591,30367,0,2] (by decide +kernel)
private theorem mask216 : Masked broadSet allowed [313] owners false [64153,64327,65257,65551,65581,65647,68071,68437,69247,69661,70393,70663,71551,72493,72643,73063,73453,73951,74167,74623,75937,76471,76603,76837,77317,77557,78121,78607,79423,80263,82231,82483,82903,84967,85093,85711] := decode_mask [0,0,0,0,0,0,0,0,0,571,0,0,2,0,2,9133,0,0,0,0,883,0,1741,0,0,2,0,0,0,0,0,0,0,2,0,0] (by decide +kernel)
private theorem mask252 : Masked broadSet allowed [313] owners false [85843,86371,87277,88321,90217,91393,91807,92377,92383,93481,93703,94291,94993,95383,95911,99223,100447,101293,101503,101701,102121,102607,102967,104233,104701,106261,106303,106753,106963,107671,107773,110281,110527,111487,112501,113023] := decode_mask [0,2,0,2,571,45697,0,2,0,0,2,0,0,0,0,0,0,50647,2,0,0,0,0,2,2,2,0,53377,2,313,0,0,0,2,2,883] (by decide +kernel)
private theorem mask288 : Masked broadSet allowed [313] owners false [113083,113143,113383,114073,114691,115153,115327,115777,116167,117127,117787,117973,118051,118387,118861,120097,120157,120223,120691,121453,122053,122323,124183,126151,127033,128047,128287,128311,128683,128857,130183,130513,130621,130783,131071] := decode_mask [1663,14143,0,0,0,2,0,2,2,0,2677,0,0,1741,0,0,0,2,2,60727,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0] (by decide +kernel)
private theorem masked : Masked broadSet allowed [313] owners false broadKeep := (mask_append (mask_append (mask_append mask0 mask36) (mask_append mask72 mask108)) (mask_append (mask_append mask144 mask180) (mask_append mask216 (mask_append mask252 mask288))))
private def upper (p : ℕ) : ℚ :=
(if p<9343 then (if p<1213 then (if p<211 then (if p<61 then (if p<31 then (if p<7 then (if p=3 then (666666667/500000000:ℚ) else 1) else if p=7 then (1142857143/1000000000:ℚ) else (if p=13 then (1076923077/1000000000:ℚ) else 1)) else if p=31 then (206451613/200000000:ℚ) else (if p<43 then (if p=37 then (256756757/250000000:ℚ) else 1) else if p=43 then (1023441759/1000000000:ℚ) else 1)) else if p=61 then (1016979561/1000000000:ℚ) else (if p<127 then (if p<73 then (if p=67 then (1014981069/1000000000:ℚ) else 1) else if p=73 then (1013807129/1000000000:ℚ) else (if p=103 then (100978533/100000000:ℚ) else 1)) else if p=127 then (1007903193/1000000000:ℚ) else (if p<157 then (if p=151 then (503398989/500000000:ℚ) else 1) else if p=157 then (1006569779/1000000000:ℚ) else 1))) else if p=211 then (502463669/500000000:ℚ) else (if p<577 then (if p<421 then (if p<271 then (if p=241 then (200833319/200000000:ℚ) else 1) else if p=271 then (501892371/500000000:ℚ) else (if p=373 then (62671379/62500000:ℚ) else 1)) else if p=421 then (1002241879/1000000000:ℚ) else (if p<541 then (if p=487 then (50077007/50000000:ℚ) else 1) else if p=541 then (50099271/50000000:ℚ) else 1)) else if p=577 then (250435323/250000000:ℚ) else (if p<967 then (if p<631 then (if p=607 then (1001699017/1000000000:ℚ) else 1) else if p=631 then (1001620863/1000000000:ℚ) else (if p=823 then (500569563/500000000:ℚ) else 1)) else if p=967 then (1001034127/1000000000:ℚ) else (if p<1153 then (if p=1087 then (250229991/250000000:ℚ) else 1) else if p=1153 then (1000859121/1000000000:ℚ) else 1)))) else if p=1213 then (100079459/100000000:ℚ) else (if p<4621 then (if p<2887 then (if p<1951 then (if p<1801 then (if p=1291 then (500387297/500000000:ℚ) else 1) else if p=1801 then (250142467/250000000:ℚ) else (if p=1933 then (125066369/125000000:ℚ) else 1)) else if p=1951 then (1000000001/1000000000:ℚ) else (if p<2311 then (if p=2143 then (1000422347/1000000000:ℚ) else 1) else if p=2311 then (1000446241/1000000000:ℚ) else 1)) else if p=2887 then (1000346381/1000000000:ℚ) else (if p<4027 then (if p<3343 then (if p=3001 then (1000333223/1000000000:ℚ) else 1) else if p=3343 then (1000299133/1000000000:ℚ) else (if p=3391 then (500165887/500000000:ℚ) else 1)) else if p=4027 then (250062081/250000000:ℚ) else (if p<4597 then (if p=4327 then (1000000001/1000000000:ℚ) else 1) else if p=4597 then (500108767/500000000:ℚ) else 1))) else if p=4621 then (1000202879/1000000000:ℚ) else (if p<5737 then (if p<5167 then (if p<4831 then (if p=4663 then (200042891/200000000:ℚ) else 1) else if p=4831 then (1000136197/1000000000:ℚ) else (if p=5023 then (1000000001/1000000000:ℚ) else 1)) else if p=5167 then (1953503/1953125:ℚ) else (if p<5503 then (if p=5323 then (125023483/125000000:ℚ) else 1) else if p=5503 then (1000000001/1000000000:ℚ) else 1)) else if p=5737 then (1000000001/1000000000:ℚ) else (if p<8191 then (if p<7207 then (if p=6781 then (1000110603/1000000000:ℚ) else 1) else if p=7207 then (500069377/500000000:ℚ) else (if p=8053 then (500062089/500000000:ℚ) else 1)) else if p=8191 then (500061043/500000000:ℚ) else (if p<9241 then (if p=9157 then (100014667/100000000:ℚ) else 1) else if p=9241 then (100016233/100000000:ℚ) else 1))))) else if p=9343 then (1000000001/1000000000:ℚ) else (if p<34543 then (if p<16111 then (if p<13183 then (if p<11923 then (if p<10333 then (if p=10111 then (1000098903/1000000000:ℚ) else 1) else if p=10333 then (500048389/500000000:ℚ) else (if p=11551 then (1000086573/1000000000:ℚ) else 1)) else if p=11923 then (1000000001/1000000000:ℚ) else (if p<12553 then (if p=12007 then (200016657/200000000:ℚ) else 1) else if p=12553 then (1000000001/1000000000:ℚ) else 1)) else if p=13183 then (1000000001/1000000000:ℚ) else (if p<14407 then (if p<13903 then (if p=13567 then (1000073709/1000000000:ℚ) else 1) else if p=13903 then (1000071927/1000000000:ℚ) else (if p=14173 then (500009221/500000000:ℚ) else 1)) else if p=14407 then (1000089507/1000000000:ℚ) else (if p<16033 then (if p=15583 then (1000000001/1000000000:ℚ) else 1) else if p=16033 then (1000000001/1000000000:ℚ) else 1))) else if p=16111 then (100006207/100000000:ℚ) else (if p<22153 then (if p<19423 then (if p<16747 then (if p=16381 then (1000061047/1000000000:ℚ) else 1) else if p=16747 then (1000059713/1000000000:ℚ) else (if p=18313 then (1000000001/1000000000:ℚ) else 1)) else if p=19423 then (1000000001/1000000000:ℚ) else (if p<21487 then (if p=20533 then (1000000001/1000000000:ℚ) else 1) else if p=21487 then (50002327/50000000:ℚ) else 1)) else if p=22153 then (1000045141/1000000000:ℚ) else (if p<27763 then (if p<24007 then (if p=23977 then (125000711/125000000:ℚ) else 1) else if p=24007 then (200008331/200000000:ℚ) else (if p=24547 then (1000040739/1000000000:ℚ) else 1)) else if p=27763 then (1000000001/1000000000:ℚ) else (if p<33493 then (if p=32911 then (200006077/200000000:ℚ) else 1) else if p=33493 then (1000029857/1000000000:ℚ) else 1)))) else if p=34543 then (1000000001/1000000000:ℚ) else (if p<94291 then (if p<58321 then (if p<49927 then (if p<47497 then (if p=46093 then (1000000001/1000000000:ℚ) else 1) else if p=47497 then (1000002633/1000000000:ℚ) else (if p=49057 then (200004077/200000000:ℚ) else 1)) else if p=49927 then (100002003/100000000:ℚ) else (if p<57037 then (if p=53503 then (1000018691/1000000000:ℚ) else 1) else if p=57037 then (1000017533/1000000000:ℚ) else 1)) else if p=58321 then (1000000001/1000000000:ℚ) else (if p<76471 then (if p<73951 then (if p=73453 then (1000000001/1000000000:ℚ) else 1) else if p=73951 then (1000000001/1000000000:ℚ) else (if p=74623 then (1000013401/1000000000:ℚ) else 1)) else if p=76471 then (1000013077/1000000000:ℚ) else (if p<92383 then (if p=78607 then (500006361/500000000:ℚ) else 1) else if p=92383 then (40000433/40000000:ℚ) else 1))) else if p=94291 then (1000000001/1000000000:ℚ) else (if p<117127 then (if p<102607 then (if p<95383 then (if p=94993 then (1000000001/1000000000:ℚ) else 1) else if p=95383 then (1000000001/1000000000:ℚ) else (if p=102121 then (1000000001/1000000000:ℚ) else 1)) else if p=102607 then (500004873/500000000:ℚ) else (if p<115327 then (if p=114073 then (1000008767/1000000000:ℚ) else 1) else if p=115327 then (1000008671/1000000000:ℚ) else 1)) else if p=117127 then (500004269/500000000:ℚ) else (if p<130183 then (if p<122323 then (if p=122053 then (1000000001/1000000000:ℚ) else 1) else if p=122323 then (1000000001/1000000000:ℚ) else (if p=127033 then (15625123/15625000:ℚ) else 1)) else if p=130183 then (1000000001/1000000000:ℚ) else (if p<131071 then (if p=130513 then (1000000001/1000000000:ℚ) else 1) else if p=131071 then (100000763/100000000:ℚ) else 1))))))
private def transfer (p : ℕ) : ℚ :=
(if p<2311 then (if p<373 then (if p<127 then (if p<67 then (if p<61 then (if p=43 then (1000181719/1000000000:ℚ) else 1) else if p=61 then (125072083/125000000:ℚ) else 1) else if p=67 then (250013719/250000000:ℚ) else (if p<103 then (if p=73 then (125013379/125000000:ℚ) else 1) else if p=103 then (200015171/200000000:ℚ) else 1)) else if p=127 then (1000028949/1000000000:ℚ) else (if p<211 then (if p<157 then (if p=151 then (1000174307/1000000000:ℚ) else 1) else if p=157 then (250049771/250000000:ℚ) else 1) else if p=211 then (500093557/500000000:ℚ) else (if p<271 then (if p=241 then (500008573/500000000:ℚ) else 1) else if p=271 then (250023589/250000000:ℚ) else 1))) else if p=373 then (200012187/200000000:ℚ) else (if p<631 then (if p<541 then (if p<487 then (if p=421 then (1000053987/1000000000:ℚ) else 1) else if p=487 then (250016043/250000000:ℚ) else 1) else if p=541 then (1000231107/1000000000:ℚ) else (if p<607 then (if p=577 then (40000327/40000000:ℚ) else 1) else if p=607 then (200010297/200000000:ℚ) else 1)) else if p=631 then (1000036019/1000000000:ℚ) else (if p<1933 then (if p<1801 then (if p=1213 then (200004339/200000000:ℚ) else 1) else if p=1801 then (250003653/250000000:ℚ) else 1) else if p=1933 then (500006807/500000000:ℚ) else (if p<2143 then (if p=1951 then (500032037/500000000:ℚ) else 1) else if p=2143 then (200002121/200000000:ℚ) else 1)))) else if p=2311 then (500006761/500000000:ℚ) else (if p<16273 then (if p<9157 then (if p<4831 then (if p<3391 then (if p=2683 then (1000008471/1000000000:ℚ) else 1) else if p=3391 then (1953197/1953125:ℚ) else 1) else if p=4831 then (1000103509/1000000000:ℚ) else (if p<8017 then (if p=6277 then (500039831/500000000:ℚ) else 1) else if p=8017 then (1000062371/1000000000:ℚ) else 1)) else if p=9157 then (500027303/500000000:ℚ) else (if p<11923 then (if p<10267 then (if p=9241 then (100005411/100000000:ℚ) else 1) else if p=10267 then (500024351/500000000:ℚ) else 1) else if p=11923 then (250002621/250000000:ℚ) else (if p<14407 then (if p=14173 then (50000441/50000000:ℚ) else 1) else if p=14407 then (1000034707/1000000000:ℚ) else 1))) else if p=16273 then (1000007681/1000000000:ℚ) else (if p<32077 then (if p<25111 then (if p<23857 then (if p=22921 then (200004363/200000000:ℚ) else 1) else if p=23857 then (1000020959/1000000000:ℚ) else 1) else if p=25111 then (125002489/125000000:ℚ) else (if p<26161 then (if p=25741 then (40000777/40000000:ℚ) else 1) else if p=26161 then (1000019113/1000000000:ℚ) else 1)) else if p=32077 then (250003897/250000000:ℚ) else (if p<53887 then (if p<51061 then (if p=47497 then (1000010527/1000000000:ℚ) else 1) else if p=51061 then (15625153/15625000:ℚ) else 1) else if p=53887 then (1000009279/1000000000:ℚ) else (if p<65257 then (if p=61027 then (1000008193/1000000000:ℚ) else 1) else if p=65257 then (500003831/500000000:ℚ) else 1)))))
private def children (p : ℕ) : List ℕ :=
(if p<44383 then (if p<18313 then (if p<9157 then (if p<4621 then (if p<1213 then (if p<541 then (if p<487 then (if p=421 then [211] else []) else if p=487 then [61] else []) else if p=541 then [271] else (if p<1153 then (if p=823 then [103] else []) else if p=1153 then [577] else [])) else if p=1213 then [607] else (if p<2683 then (if p<2143 then (if p=1951 then [61] else []) else if p=2143 then [67] else []) else if p=2683 then [61] else (if p=4327 then [541] else []))) else if p=4621 then [2311] else (if p<6277 then (if p<5503 then (if p<5023 then (if p=4831 then [151] else []) else if p=5023 then [157] else []) else if p=5503 then [43] else (if p=5737 then [151] else [])) else if p=6277 then [73,43] else (if p<6907 then (if p<6793 then (if p=6781 then [3391] else []) else if p=6793 then [43] else []) else if p=6907 then [157] else (if p=8017 then [211] else [])))) else if p=9157 then [241] else (if p<14347 then (if p<10267 then (if p<9661 then (if p<9343 then (if p=9283 then [211] else []) else if p=9343 then [73] else []) else if p=9661 then [4831] else (if p=9781 then [73,67] else [])) else if p=10267 then [151] else (if p<13183 then (if p<12553 then (if p=11923 then [271] else []) else if p=12553 then [6277] else []) else if p=13183 then [103] else (if p=14173 then [373] else []))) else if p=14347 then [211] else (if p<16033 then (if p<15583 then (if p<15493 then (if p=14407 then [1801] else []) else if p=15493 then [61,127] else []) else if p=15583 then [487] else (if p=15607 then [1951] else [])) else if p=16033 then [8017] else (if p<18127 then (if p<16411 then (if p=16273 then [103] else []) else if p=16411 then [373] else []) else if p=18127 then [103] else (if p=18223 then [67] else []))))) else if p=18313 then [9157] else (if p<28813 then (if p<23857 then (if p<19423 then (if p<18523 then (if p<18481 then (if p=18427 then [271] else []) else if p=18481 then [9241] else []) else if p=18523 then [421] else (if p=18541 then [127,73] else [])) else if p=19423 then [607] else (if p<20983 then (if p<20533 then (if p=20233 then [67,151] else []) else if p=20533 then [10267] else []) else if p=20983 then [61,43] else (if p=22921 then [73,157] else []))) else if p=23857 then [151] else (if p<26161 then (if p<25111 then (if p<25057 then (if p=23977 then [631] else []) else if p=25057 then [67] else []) else if p=25111 then [73,43] else (if p=25741 then [61,211] else [])) else if p=26161 then [127,103] else (if p<27763 then (if p<27631 then (if p=27127 then [3391] else []) else if p=27631 then [157] else []) else if p=27763 then [631] else (if p=28627 then [421] else [])))) else if p=28813 then [14407] else (if p<36313 then (if p<32341 then (if p<31231 then (if p<30271 then (if p=29401 then [61,241] else []) else if p=30271 then [43] else []) else if p=31231 then [61] else (if p=32077 then [43,373] else [])) else if p=32341 then [157,103] else (if p<34687 then (if p<34543 then (if p=34303 then [67] else []) else if p=34543 then [127] else []) else if p=34687 then [271] else (if p=35257 then [61] else []))) else if p=36313 then [67,271] else (if p<39877 then (if p<37087 then (if p<36787 then (if p=36541 then [151] else []) else if p=36787 then [541] else []) else if p=37087 then [61] else (if p=37993 then [157] else [])) else if p=39877 then [157,127] else (if p<42943 then (if p<42703 then (if p=42193 then [73] else []) else if p=42703 then [157] else []) else if p=42943 then [61] else (if p=44041 then [61] else [])))))) else if p=44383 then [73] else (if p<82483 then (if p<64327 then (if p<51481 then (if p<47743 then (if p<47497 then (if p<46093 then (if p=45841 then [22921] else []) else if p=46093 then [1213] else []) else if p=47497 then [127] else (if p=47713 then [23857] else [])) else if p=47743 then [373] else (if p<51061 then (if p<50263 then (if p=50221 then [25111] else []) else if p=50263 then [103,61] else []) else if p=51061 then [211] else (if p=51361 then [61,421] else []))) else if p=51481 then [25741] else (if p<55207 then (if p<53593 then (if p<52321 then (if p=52201 then [43,607] else []) else if p=52321 then [26161] else []) else if p=53593 then [211,127] else (if p=53887 then [421] else [])) else if p=55207 then [103,67] else (if p<61027 then (if p<58321 then (if p=56473 then [151] else []) else if p=58321 then [241] else []) else if p=61027 then [73] else (if p=64153 then [32077] else [])))) else if p=64327 then [43] else (if p<72493 then (if p<68071 then (if p<65581 then (if p<65551 then (if p=65257 then [67,487] else []) else if p=65551 then [241] else []) else if p=65581 then [271] else (if p=65647 then [373] else [])) else if p=68071 then [127,67] else (if p<70393 then (if p<69247 then (if p=68437 then [1801] else []) else if p=69247 then [541] else []) else if p=70393 then [61,577] else (if p=70663 then [73] else []))) else if p=72493 then [67,541] else (if p<77317 then (if p<74167 then (if p<73951 then (if p=73453 then [1933] else []) else if p=73951 then [2311] else []) else if p=74167 then [127,73] else (if p=76837 then [103,373] else [])) else if p=77317 then [67,577] else (if p<80263 then (if p<79423 then (if p=78121 then [67] else []) else if p=79423 then [73] else []) else if p=80263 then [127] else (if p=82231 then [541] else []))))) else if p=82483 then [1213] else (if p<110527 then (if p<95383 then (if p<87277 then (if p<85711 then (if p<85093 then (if p=82903 then [241,43] else []) else if p=85093 then [271,157] else []) else if p=85711 then [487] else (if p=85843 then [1951] else [])) else if p=87277 then [151] else (if p<94291 then (if p<93481 then (if p=91807 then [151] else []) else if p=93481 then [43] else []) else if p=94291 then [2143] else (if p=94993 then [47497] else []))) else if p=95383 then [11923] else (if p<102121 then (if p<100447 then (if p<99223 then (if p=95911 then [631] else []) else if p=99223 then [157] else []) else if p=100447 then [73,43] else (if p=101701 then [241,211] else [])) else if p=102121 then [51061] else (if p<107773 then (if p<106303 then (if p=102967 then [211,61] else []) else if p=106303 then [151] else []) else if p=107773 then [53887] else (if p=110281 then [67] else [])))) else if p=110527 then [157] else (if p<124183 then (if p<118861 then (if p<117973 then (if p<114691 then (if p=113383 then [14173] else []) else if p=114691 then [541] else []) else if p=117973 then [61] else (if p=118051 then [2683] else [])) else if p=118861 then [103,577] else (if p<122053 then (if p<120157 then (if p=120097 then [103] else []) else if p=120157 then [73] else []) else if p=122053 then [61027] else (if p=122323 then [577] else []))) else if p=124183 then [43] else (if p<128857 then (if p<128311 then (if p<128287 then (if p=128047 then [151] else []) else if p=128287 then [211] else []) else if p=128311 then [43,373] else (if p=128683 then [607] else [])) else if p=128857 then [3391] else (if p<130621 then (if p<130513 then (if p=130183 then [16273] else []) else if p=130513 then [65257] else []) else if p=130621 then [271,241] else (if p=130783 then [67,61] else [])))))))
private def xs0 : List ℕ := [3,7,13,31,37,43,61,67,73,103,127,151,157,211,241,271,373,421,8017,9283]
private theorem row0 : xs0.all (forestRow broadSet children upper transfer) = true := by decide +kernel
private theorem prod0 : (xs0.map upper).prod = (7642071566176189988821786354836269534745911335358600073835994431408538461623945834218331651293057482958539982221392425261338122275960878833958073879594353677/3906250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℚ) := by decide +kernel
private def xs20 : List ℕ := [14347,51061,53593,102967,128287,487,1951,2683,15493,20983,25741,29401,31231,35257,37087,42943,44041,51361,70393,117973]
private theorem row20 : xs20.all (forestRow broadSet children upper transfer) = true := by decide +kernel
private theorem prod20 : (xs20.map upper).prod = (50077007050077007/50000000000000000:ℚ) := by decide +kernel
private def xs40 : List ℕ := [541,11923,18427,34687,65581,85093,130621,577,607,631,823,13183,16273,18127,26161,50263,55207,76837,118861,120097]
private theorem row40 : xs40.all (forestRow broadSet children upper transfer) = true := by decide +kernel
private theorem prod40 : (xs40.map upper).prod = (6301327332639790411889071010766645618204612226274583533286009/6250000000000000000000000000000000000000000000000000000000000:ℚ) := by decide +kernel
private def xs60 : List ℕ := [967,1087,1153,122323,1213,19423,128683,1291,1801,1933,2143,18223,20233,25057,34303,36313,65257,72493,77317,78121]
private theorem row60 : xs60.all (forestRow broadSet children upper transfer) = true := by decide +kernel
private theorem prod60 : (xs60.map upper).prod = (392937769367167317595350296580393788475553211898676806560947072237151337724211900665611/390625000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℚ) := by decide +kernel
private def xs80 : List ℕ := [110281,130783,2311,2887,3001,3343,3391,4027,4327,36787,69247,82231,114691,4597,4621,73951,4663,4831,5737,10267]
private theorem row80 : xs80.all (forestRow broadSet children upper transfer) = true := by decide +kernel
private theorem prod80 : (xs80.map upper).prod = (12534744722256577823810297480368997079587971474520362128437036347780477507567907372512400478482528336857133703875463/12500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℚ) := by decide +kernel
private def xs100 : List ℕ := [23857,36541,56473,87277,91807,106303,128047,5023,6907,27631,32341,37993,39877,42703,99223,110527,5167,5323,5503,6277]
private theorem row100 : xs100.all (forestRow broadSet children upper transfer) = true := by decide +kernel
private theorem prod100 : (xs100.map upper).prod = (244233749599416498466131749110949/244140625000000000000000000000000:ℚ) := by decide +kernel
private def xs120 : List ℕ := [6793,30271,32077,52201,64327,93481,124183,128311,6781,27127,128857,7207,8053,8191,9157,58321,65551,82903,101701,9241]
private theorem row120 : xs120.all (forestRow broadSet children upper transfer) = true := by decide +kernel
private theorem prod120 : (xs120.map upper).prod = (1251006113648821841319323391475916869206101125456598918804907/1250000000000000000000000000000000000000000000000000000000000:ℚ) := by decide +kernel
private def xs140 : List ℕ := [9343,9781,18541,22921,25111,42193,44383,61027,70663,79423,100447,120157,9661,10111,10333,11551,12007,12553,13567,13903]
private theorem row140 : xs140.all (forestRow broadSet children upper transfer) = true := by decide +kernel
private theorem prod140 : (xs140.map upper).prod = (100051128557043790982740509080602008889881224063262414507491493779256141/100000000000000000000000000000000000000000000000000000000000000000000000:ℚ) := by decide +kernel
private def xs160 : List ℕ := [14173,16411,47743,65647,14407,68437,15583,85711,15607,85843,16033,16111,16381,16747,18313,18481,18523,28627,53887,20533]
private theorem row160 : xs160.all (forestRow broadSet children upper transfer) = true := by decide +kernel
private theorem prod160 : (xs160.map upper).prod = (50014540776538523752437563237961716297065302479361259655647537350635963089332519/50000000000000000000000000000000000000000000000000000000000000000000000000000000:ℚ) := by decide +kernel
private def xs180 : List ℕ := [21487,22153,23977,27763,95911,24007,24547,28813,32911,33493,34543,47497,68071,74167,80263,45841,46093,82483,47713,49057]
private theorem row180 : xs180.all (forestRow broadSet children upper transfer) = true := by decide +kernel
private theorem prod180 : (xs180.map upper).prod = (50013152782960033552571768471495734412120428302929475607333156811608624446842504863019187606289044443157/50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℚ) := by decide +kernel
private def xs200 : List ℕ := [49927,50221,51481,52321,53503,57037,64153,73453,74623,76471,78607,92383,94291,94993,95383,102121,102607,107773,113383,114073]
private theorem row200 : xs200.all (forestRow broadSet children upper transfer) = true := by decide +kernel
private theorem prod200 : (xs200.map upper).prod = (1000124803857648403090797301356563351682057162934496111177410259412424961900797256689525503281252762995426362828364147714719/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℚ) := by decide +kernel
private def xs220 : List ℕ := [115327,117127,118051,122053,127033,130183,130513,131071]
private theorem row220 : xs220.all (forestRow broadSet children upper transfer) = true := by decide +kernel
private theorem prod220 : (xs220.map upper).prod = (781275558125758276950827666950339908684503138380159177039651/781250000000000000000000000000000000000000000000000000000000:ℚ) := by decide +kernel
private theorem folded : allowed = xs0 ++ xs20 ++ xs40 ++ xs60 ++ xs80 ++ xs100 ++ xs120 ++ xs140 ++ xs160 ++ xs180 ++ xs200 ++ xs220 := by rfl
private theorem rows : allowed.all (forestRow broadSet children upper transfer) = true := by
  rw [folded]
  simp only [List.all_append,row0,row20,row40,row60,row80,row100,row120,row140,row160,row180,row200,row220,Bool.and_self]
private theorem boundP : (∏ p∈allowed.toFinset, upper p)≤(499374809/250000000:ℚ) := by
  apply (certificate_list_budget _ _ _ _ _ rows).trans
  rw [folded]
  simp only [List.map_append,List.prod_append,prod0,prod20,prod40,prod60,prod80,prod100,prod120,prod140,prod160,prod180,prod200,prod220]
  decide +kernel
theorem forced {n : ℕ} {S : Finset ℕ} (D : Data n S) (shape : S={11,17,19,53,79}) (big : 25≤padicValNat 2 n) (h13 : 13∣n) (e11 : 4≤n.factorization 11) : 313∣n := by
  by_contra absent
  have setEq : S=broadSet.toFinset := shape.trans (by decide)
  obtain ⟨d31,d37,d43,d61,d67,d73,d103,d127,d151,d157⟩ := ten_forced D big h13
  have d211 := FiveForced53M211High.forced D shape big h13 e11
  have d241 := FiveForced53M241High.forced D shape big h13 e11
  have d271 := FiveForced53M271High.forced D shape big h13 e11
  have cover : small (ordinary n S) 131071⊆allowed.toFinset := by
    apply mask_cover D setEq (broad_cover D setEq big h13) (R:=owners) (fixed:=false) (cert:=masked)
    · simpa using absent
    · intro a am
      simp only [owners,List.mem_cons,List.not_mem_nil,or_false] at am
      rcases am with rfl
      · exact ordinary_owner D (by norm_num1 : Nat.Prime 13) (by decide) (outside_actual D (by decide)) (by norm_num1 : Nat.Prime 103) (by decide) (outside_actual D (by decide)) d103 (by decide)
    · intro h;contradiction
  have floors (p : ℕ) (pm : p∈S) : (if p=11 then 4 else 8)≤n.factorization p := by
    by_cases eq : p=11
    · subst p;simpa using e11
    · simpa [minimumExponent,eq] using minimum_exponents53 D shape h13 p pm
  have known := known_side_smooth_53 D shape
  apply weighted_mass D big (s:=broadSet) setEq (by decide : 2≤131071) (fun p => if p=11 then 4 else 8) floors cells (by decide +kernel) cover sideSmooth (fun k km => (known k km).imp_right (fun h => ⟨h.1.imp_left (fun ht => ht.trans (by decide : 65535+1≤131071+1)), h.2⟩)) (delta:=(577969/500000000:ℚ)) (bound:=(499374809/250000000:ℚ))
  · exact (weighted_table_bound D broadSet allowed setEq children upper transfer rows cover).trans boundP
  · rw [shape,sideSmooth_sum];decide +kernel
  · rw [shape];decide +kernel
end FiveForced53M313High
#print axioms FiveForced53M313High.forced
