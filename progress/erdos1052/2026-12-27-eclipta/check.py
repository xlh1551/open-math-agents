"""Exact arithmetic audit for the outside catalogue and proposed search at cost eleven. Tables are copied from Cotinus and Crownvetch."""
from fractions import Fraction as R
from functools import lru_cache
from itertools import combinations
from math import prod, isqrt
if not __debug__:
    raise RuntimeError("Run without -O")
edges={7: (570359, 566850), 13: (140718, 134689), 31: (564484, 553133), 37: (503956, 497193), 43: (10387, 3660), 61: (128968, 110950), 67: (31998, 5487), 73: (7912, 0), 103: (125743, 101256), 127: (4251, 0), 151: (47233, 14702), 157: (571534, 514357), 163: (130009, 87408), 211: (511962, 483807), 241: (39635, 7778), 271: (563934, 479273), 313: (143067, 52787), 373: (30428, 0), 421: (23924, 0), 487: (31739, 0), 541: (127868, 164), 577: (504112, 455651), 607: (514822, 453343), 631: (26663, 0), 823: (5941, 0), 967: (516448, 425649), 1087: (4000, 0), 1153: (8224, 0), 1213: (29643, 0), 1291: (26663, 0), 1303: (40072, 0), 1801: (190341, 0), 1933: (32895, 0), 2143: (23924, 0), 2311: (882813, 394537), 2503: (144532, 0), 2887: (32895, 0), 3001: (126525, 0), 3343: (32895, 0), 3361: (27512, 0), 3391: (525391, 239173), 3607: (522728, 222556), 4027: (502000, 190246), 4327: (22942, 0), 4597: (9434, 0), 4621: (765625, 144550), 4663: (45455, 0), 4831: (511425, 1000000), 5167: (502674, 102547), 5323: (34608, 0), 5503: (15139, 1000000), 5737: (13158, 0), 6277: (516448, 17156), 6781: (50782, 0), 6793: (11364, 0), 7207: (7353, 0), 7213: (45455, 0), 8053: (4000, 0), 8191: (526316, 0), 9157: (506098, 0), 9241: (531250, 0), 9343: (12659, 1000000), 9661: (22849, 1000000), 9781: (1000000, 0), 10111: (28410, 0), 10333: (5348, 0), 11551: (52632, 0), 11953: (1000000, 0), 11971: (15625, 0), 12007: (12196, 0), 12553: (32895, 0), 13567: (12196, 0), 13903: (52632, 0), 14173: (156250, 0), 14407: (522728, 0), 14431: (12659, 0), 15583: (15625, 0), 15913: (45455, 0), 16111: (52632, 0), 16381: (52632, 0), 16411: (52632, 0), 16747: (506330, 0), 17137: (526316, 0), 18313: (12196, 0), 18481: (62500, 0), 18523: (52632, 0), 19843: (45455, 0), 20023: (156250, 0), 21487: (11364, 0), 22153: (125500, 0), 22303: (12196, 0), 23977: (13158, 0), 24007: (12196, 0), 24547: (62500, 0), 27763: (52632, 0), 28627: (12196, 0), 28813: (45455, 0), 33493: (12659, 0), 34273: (52632, 0), 34543: (156250, 0), 39877: (11364, 0), 46093: (126421, 0), 47497: (522728, 0), 49057: (13158, 0), 53593: (52632, 0), 57331: (763158, 0), 73453: (250000, 0), 92383: (52632, 0), 94291: (52632, 0), 94993: (45455, 0), 113383: (250000, 0), 114661: (526316, 0), 127033: (250000, 0), 127717: (45455, 0), 144847: (45455, 0), 145723: (4000, 0), 147583: (52632, 0), 160183: (250000, 0), 177223: (4000, 0), 190387: (9434, 0), 216991: (625000, 0), 229321: (52632, 0), 234211: (522728, 0), 274093: (52632, 0), 276343: (250000, 0), 295663: (12196, 0), 368743: (11364, 0), 374203: (29412, 0), 425083: (5348, 0), 433981: (250000, 0), 444883: (250000, 0), 468421: (45455, 0), 477013: (250000, 0)}
candidates={41: [37, 43, 67, 151, 157, 163, 241, 271, 373, 577, 607, 631, 967, 1087, 1291, 2311, 2887, 3001, 3343, 3361, 3607, 4597, 5167, 5323, 10111, 11551, 12007, 13903, 14431, 17137, 19843, 21487, 22303, 24547], 53: [37, 43, 67, 151, 157, 211, 241, 271, 373, 577, 607, 631, 967, 1087, 1291, 1801, 2311, 2887, 3001, 3343, 3391, 4027, 4597, 4663, 5167, 5323, 7207, 10111, 11551, 12007, 13567, 13903, 16111, 16747, 21487, 22153, 24547]}
discount={37: 960674082, 43: 977339899, 67: 985365015, 151: 993553592, 157: 990491653, 163: 993522307, 211: 993153697, 241: 995912236, 271: 994867574, 373: 997402926, 577: 997558307, 607: 997993417, 631: 998648161, 967: 998757686, 1087: 999542120, 1291: 999379751, 1801: 999521947, 2311: 999627492, 2887: 999884464, 3001: 999743792, 3361: 999779464, 3607: 999891880, 4027: 999858325, 4597: 999859426, 5323: 999966006}
rows={(41, True, 0, 11): [(129, 999689729), (1119, 999841507)], (41, True, 0, 17): [(813, 999379483), (201, 999450501), (3261, 999534872), (6933, 999778964), (6934, 999778964), (15501, 999854606), (3873, 999912751), (1731, 999919511), (1732, 999919511)], (41, True, 0, 19): [(1821, 999514124), (453, 999553841), (111, 999737817), (15501, 999854606), (8661, 999878921), (8662, 999878921), (3873, 999912751)], (41, True, 0, 41): [(489, 999584704)], (41, True, 0, 79): [(471, 999557723), (1893, 999727003), (30333, 999898298)], (41, True, 1, 11): [(1119, 999841507)], (41, True, 1, 17): [(813, 999379483), (3261, 999534872), (6933, 999778964), (6934, 999778964), (15501, 999854606), (3873, 999912751), (1731, 999919511), (1732, 999919511)], (41, True, 1, 19): [(1821, 999514124), (453, 999553841), (15501, 999854606), (8661, 999878921), (8662, 999878921), (3873, 999912751)], (41, True, 1, 41): [(489, 999584704)], (41, True, 1, 79): [(471, 999557723), (1893, 999727003), (30333, 999898298)], (41, True, 2, 11): [(1119, 997244844)], (41, True, 2, 17): [(813, 994250242), (1731, 998698017), (1732, 998698017), (3261, 999077205), (6933, 999592734), (6934, 999592734), (3873, 999602605), (15501, 999854606)], (41, True, 2, 19): [(453, 993110309), (1821, 997508516), (3873, 999602605), (9003, 999812353), (8661, 999821158), (8662, 999821158), (15501, 999854606)], (41, True, 2, 41): [(489, 993109701), (10083, 999847175), (10084, 999847175)], (41, True, 2, 79): [(471, 990053582), (1893, 998375533), (9003, 999812353), (30333, 999898298)], (41, False, 0, 11): [(129, 999689729), (2901, 999837652), (2902, 999837652), (10821, 999843009), (10029, 999845548), (723, 999895442), (724, 999895442), (1119, 999920750)], (41, False, 0, 17): [(813, 999379483), (201, 999450501), (3261, 999534872), (6933, 999778964), (6934, 999778964), (15501, 999854606), (3873, 999912751), (1731, 999919511), (1732, 999919511), (1119, 999920750)], (41, False, 0, 19): [(1821, 999514124), (453, 999553841), (111, 999737817), (10029, 999845548), (15501, 999854606), (8661, 999878921), (8662, 999878921), (3873, 999912751)], (41, False, 0, 41): [(489, 999584704), (10821, 999843009)], (41, False, 0, 79): [(471, 999557723), (1893, 999727003), (30333, 999898298)], (41, False, 1, 11): [(2901, 999837652), (2902, 999837652), (10821, 999843009), (10029, 999845548), (723, 999895442), (724, 999895442), (1119, 999920750)], (41, False, 1, 17): [(813, 999379483), (3261, 999534872), (6933, 999778964), (6934, 999778964), (15501, 999854606), (3873, 999912751), (1731, 999919511), (1732, 999919511), (1119, 999920750)], (41, False, 1, 19): [(1821, 999514124), (453, 999553841), (10029, 999845548), (15501, 999854606), (8661, 999878921), (8662, 999878921), (3873, 999912751)], (41, False, 1, 41): [(489, 999584704), (10821, 999843009)], (41, False, 1, 79): [(471, 999557723), (1893, 999727003), (30333, 999898298)], (41, False, 2, 11): [(723, 997849681), (724, 997849681), (1119, 998621472), (2901, 999216403), (2902, 999216403), (10821, 999788956), (10029, 999845548), (13791, 999926815), (13792, 999926815), (15969, 999935219), (15970, 999935219), (15971, 999935219)], (41, False, 2, 17): [(813, 994250242), (1119, 998621472), (1731, 998698017), (1732, 998698017), (3261, 999077205), (6933, 999592734), (6934, 999592734), (3873, 999602605), (15501, 999854606)], (41, False, 2, 19): [(453, 993110309), (1821, 997508516), (3873, 999602605), (9003, 999812353), (8661, 999821158), (8662, 999821158), (10029, 999845548), (15501, 999854606), (13791, 999926815)], (41, False, 2, 41): [(489, 993109701), (10821, 999788956), (10083, 999847175), (10084, 999847175)], (41, False, 2, 79): [(471, 990053582), (1893, 998375533), (9003, 999812353), (30333, 999898298)], (53, True, 0, 11): [(129, 999689729), (1119, 999841507)], (53, True, 0, 17): [(813, 999379483), (201, 999450501), (3261, 999534872), (6933, 999778964), (6934, 999778964), (15501, 999854606), (5403, 999908695), (3873, 999912751), (1731, 999919511), (1732, 999919511), (21621, 999930120)], (53, True, 0, 19): [(1821, 999514124), (453, 999553841), (111, 999737817), (15501, 999854606), (8661, 999878921), (8662, 999878921), (12081, 999884369), (3873, 999912751)], (53, True, 0, 53): [(10173, 999550297), (633, 999712438), (12081, 999884369), (5403, 999908695), (40701, 999925398), (21621, 999930120)], (53, True, 0, 79): [(471, 999557723), (1893, 999727003), (30333, 999898298)], (53, True, 1, 11): [(1119, 999841507)], (53, True, 1, 17): [(813, 999379483), (3261, 999534872), (6933, 999778964), (6934, 999778964), (15501, 999854606), (5403, 999908695), (3873, 999912751), (1731, 999919511), (1732, 999919511), (21621, 999930120)], (53, True, 1, 19): [(1821, 999514124), (453, 999553841), (15501, 999854606), (8661, 999878921), (8662, 999878921), (12081, 999884369), (3873, 999912751)], (53, True, 1, 53): [(10173, 999550297), (633, 999712438), (12081, 999884369), (5403, 999908695), (40701, 999925398), (21621, 999930120)], (53, True, 1, 79): [(471, 999557723), (1893, 999727003), (30333, 999898298)], (53, True, 2, 11): [(1119, 997244844)], (53, True, 2, 17): [(813, 994250242), (1731, 998698017), (1732, 998698017), (3261, 999077205), (6933, 999592734), (6934, 999592734), (3873, 999602605), (5403, 999669662), (15501, 999854606), (21621, 999930120)], (53, True, 2, 19): [(453, 993110309), (1821, 997508516), (3873, 999602605), (9003, 999812353), (12081, 999813537), (8661, 999821158), (8662, 999821158), (15501, 999854606)], (53, True, 2, 53): [(633, 992868103), (10173, 999550297), (5403, 999669662), (12081, 999813537), (40701, 999925398), (21621, 999930120)], (53, True, 2, 79): [(471, 990053582), (1893, 998375533), (9003, 999812353), (30333, 999898298)], (53, False, 0, 11): [(129, 999689729), (2901, 999837652), (2902, 999837652), (10029, 999845548), (13989, 999887916), (723, 999895442), (724, 999895442), (1119, 999920750)], (53, False, 0, 17): [(813, 999379483), (201, 999450501), (3261, 999534872), (6933, 999778964), (6934, 999778964), (15501, 999854606), (5403, 999908695), (3873, 999912751), (1731, 999919511), (1732, 999919511), (1119, 999920750), (21621, 999930120)], (53, False, 0, 19): [(1821, 999514124), (453, 999553841), (111, 999737817), (10029, 999845548), (15501, 999854606), (8661, 999878921), (8662, 999878921), (12081, 999884369), (3873, 999912751)], (53, False, 0, 53): [(10173, 999550297), (633, 999712438), (12081, 999884369), (13989, 999887916), (5403, 999908695), (40701, 999925398), (21621, 999930120)], (53, False, 0, 79): [(471, 999557723), (1893, 999727003), (30333, 999898298)], (53, False, 1, 11): [(2901, 999837652), (2902, 999837652), (10029, 999845548), (13989, 999887916), (723, 999895442), (724, 999895442), (1119, 999920750)], (53, False, 1, 17): [(813, 999379483), (3261, 999534872), (6933, 999778964), (6934, 999778964), (15501, 999854606), (5403, 999908695), (3873, 999912751), (1731, 999919511), (1732, 999919511), (1119, 999920750), (21621, 999930120)], (53, False, 1, 19): [(1821, 999514124), (453, 999553841), (10029, 999845548), (15501, 999854606), (8661, 999878921), (8662, 999878921), (12081, 999884369), (3873, 999912751)], (53, False, 1, 53): [(10173, 999550297), (633, 999712438), (12081, 999884369), (13989, 999887916), (5403, 999908695), (40701, 999925398), (21621, 999930120)], (53, False, 1, 79): [(471, 999557723), (1893, 999727003), (30333, 999898298)], (53, False, 2, 11): [(723, 997849681), (724, 997849681), (1119, 998621472), (2901, 999216403), (2902, 999216403), (10029, 999845548), (13989, 999887916), (13791, 999926815), (13792, 999926815), (15969, 999935219), (15970, 999935219), (15971, 999935219)], (53, False, 2, 17): [(813, 994250242), (1119, 998621472), (1731, 998698017), (1732, 998698017), (3261, 999077205), (6933, 999592734), (6934, 999592734), (3873, 999602605), (5403, 999669662), (15501, 999854606), (21621, 999930120)], (53, False, 2, 19): [(453, 993110309), (1821, 997508516), (3873, 999602605), (9003, 999812353), (12081, 999813537), (8661, 999821158), (8662, 999821158), (10029, 999845548), (15501, 999854606), (13791, 999926815)], (53, False, 2, 53): [(633, 992868103), (10173, 999550297), (5403, 999669662), (12081, 999813537), (13989, 999887916), (40701, 999925398), (21621, 999930120)], (53, False, 2, 79): [(471, 990053582), (1893, 998375533), (9003, 999812353), (30333, 999898298)]}
assert (len(edges),len(discount),len(rows))==(133,25,60)
L=R(13000,12999)
def pc(x,p):
    c=0
    while x%p==0:c+=1;x//=p
    return c
def Y(q):return R(q*10**6-edges.get(q,(10**6,0))[0],10**6*(q+1))
def F(q):return L**pc(q+1,2)*R(q*10**6-edges[q][1],10**6*(q+1))
def B(q):return R(discount.get(q,10**9),10**9)
def A(q):return min(1,Y(q)/B(q))
def subsets(xs):
    for n in range(len(xs)+1):yield from combinations(xs,n)
def counters(k,n):
    if n==1:
        yield (k,)
    else:
        for h in range(k+1):
            for v in counters(k-h,n-1):yield (h,)+v
base={(41,True):890564858,(41,False):885572210,(53,True):889879054,(53,False):884985935}
labels=(11,17,19,53,79)
low=(37,43,67,157,211,151,271,373,577,607,631,1291,1801,1087,2311,3001,4027,2887)
high=(37,43,67,157,211,151,271,241,373,577,607,631,967,1291,1801,1087,2311,3001)
small=(37,43,67,157,163,151,271,373,577,607,631,1291,1087,2311,3001)
wide=(37,43,67,157,163,151,271,241,373,577,607,631,967,1291,1087)
assert 2*262144**58==2**1045<17**256
def audit(t,a,b,k,cut):
    S=(11,17,19,t,79)
    paid=[q for q in candidates[t] if not a or q in (43,373) or (q+1)%11]
    assert base[t,a]==int(prod(B(q) for q in paid)*10**9)
    free=R(6429641,8000000)*(1 if b else R(7608879,8000000))*R(126995749,128000000)*R(2047618421,2048000000)*R(49151,49152)
    assert free==prod(Y(q) for q in (7,31,127,8191) if not b or q!=31)*R(49151,49152)
    rate=L**(15 if b else 10)*(R(31*61,32*62) if b else 1)*R(base[t,a],10**9)
    cap=R(2,3)*(1+R(1,2**30))*(1+R(1,11**(2 if a else 6)))*(1+R(1,17**8))**4
    flags=((low if a else high) if t==53 else (small if a else wide))
    assert set(flags) <= set(paid)
    @lru_cache(None)
    def val(s,q):return int(s==11) if a and q==373 else min(3,pc(q+1,s))
    @lru_cache(None)
    def row(s,n,binary):
        row=rows[t,a,2 if binary else 0,s]
        return [R(num,10**9) for code,num in row if code//3 not in flags[:n]]+[R(999938964,10**9)]*11
    @lru_cache(None)
    def weight(g,n,binary):
        return prod(prod(row(s,n,binary)[:k]) for s,k in zip(S,g))
    states=[]
    assert len(set(counters(11,5)))==1365
    initial=0
    for h in counters(11,5):
        M=prod(s**i for s,i in zip(S,h)); m=M.bit_length()
        assert 39 <= m <= 70
        Q=262144
        fixed=rate*(1-R(5,Q))*(R(251329,251314)**(k if cut==0 else 1) if m<=62 else 1)
        r=R(2**(m+1),3*M)
        if r>=1:continue
        U=cap*L**m
        if fixed*free*weight(h,0,False)>U:continue
        initial+=1
        for C in subsets((7,127) if b else (7,31,127)):
            adjusted=free/prod(Y(q) for q in C)
            pay=fixed*prod(F(q) for q in C)
            if pay*adjusted*weight(h,0,False)<=U:
                states.append((h,M,C,frozenset(),adjusted,pay,r,U))
    counts=[len(states)]
    for n in range(3,len(flags)+1,3):
        new=[]
        for h,M,C,E,adj,pay,r,U in states:
            for add in subsets(flags[n-3:n]):
                e=E.union(add)
                g=tuple(k-sum(val(s,q) for q in e) for s,k in zip(S,h))
                if min(g)<0:continue
                factor=R(251329,251314)**(k-1) if M.bit_length()<=62 and n>=cut>0 else 1
                if pay*factor*r>U*prod(B(q) for q in e):continue
                if factor*pay*adj*prod(A(q) for q in e)*weight(g,n,False)>U:continue
                if adj*prod(Y(q) for q in e)*weight(g,n,True)>r*(1+R(1,2**30)):continue
                new.append((h,M,C,e,adj,pay,r,U))
        states=new
        counts.append(len(states))
    result=sorted((h,tuple(sorted(C)),tuple(sorted(e))) for h,M,C,e,*_ in states)
    assert len(set(result))==len(result)
    assert all(v[1] and v[4] and v[0]<=3 for v,C,E in result)
    assert all(49<=M.bit_length()<=62 for h,M,*_ in states)

    if a:
        assert 373 in paid and R(1001,1000)*B(373)<=1
        assert [q for q in paid if (q+1)%11==0]==[43,373]
        assert 44==4*11 and 374==2*11*17
        margins=[]
        for h,M,C,E,adj,pay,r,U in states:
            assert not C
            g=tuple(k-sum(val(s,q) for q in E) for s,k in zip(S,h))
            lhs=pay*adj*prod(A(q) for q in E)*weight(g,18,False)
            assert 0<lhs<=U<R(1001,1000)*lhs
            margins.append((U/lhs-1)*10**6)
        assert 667<max(margins)<668
        print("All low rows fail the strengthened inequality. Maximum headroom < 668 ppm.")
    return result



def refine(a):
    source=audit(53,a,a,5 if a else 4,0)
    assert len(source)==(25 if a else 14)
    assert all(pc(q+1,p)<=3 for p in labels for q in candidates[53])
    removed=[]
    kept=[]
    for j,(v,C,E) in enumerate(source,1):
        assert not C
        full=tuple(sum(pc(q+1,s) for q in E) for s in labels)
        if a:
            assert full[0]==(43 in E)+(373 in E)
        if any(x>y for x,y in zip(full,v)) or (a and full[0]!=v[0]):
            removed.append(j)
        else:
            kept.append((v,C,E))
    assert removed==([13,14,16,17,18,23,24,25] if a else [])
    assert len(kept)==(17 if a else 14)
    assert len({v for v,C,E in kept})==(6 if a else 10)
    print("exponent", "two" if a else "divisible by four",len(source),"to",len(kept),"removed",removed)
    return kept


@lru_cache(None)
def weights(q):
    return tuple(pc(q+1,s) for s in labels)

def branch(rest,later,V):
    yield V,rest
    for i,q in enumerate(later):
        rem=tuple(x-y for x,y in zip(rest,weights(q)))
        if min(rem)>=0:
            yield from branch(rem,later[i+1:],V+(q,))

def extend(a):
    flags=low if a else high
    later=tuple(q for q in candidates[53] if q not in flags)
    assert len(later)==19
    free=R(49151,49152)*prod(Y(q) for q in (7,31,127,8191) if not a or q!=31)
    fixed=L**(15 if a else 10)*(R(31*61,32*62) if a else 1)*R(base[53,a],10**9)*(1-R(5,262144))*R(251329,251314)**(5 if a else 4)
    cap=R(2,3)*(1+R(1,2**30))*(1+R(1,11**(2 if a else 6)))*(1+R(1,17**8))**4
    result=[]
    cases=0
    for h,C,E in refine(a):
        M=prod(p**u for p,u in zip(labels,h))
        m=M.bit_length()
        U=cap*L**m
        r=R(2**(m+1),3*M)
        rest=tuple(x-sum(pc(q+1,s) for q in E) for s,x in zip(labels,h))
        for V,g in branch(rest,later,E):
            cases+=1
            if fixed*r>U*prod(B(q) for q in V):continue
            if free*prod(Y(q) for q in V)*R(32767,32769)**sum(g)>r*(1+R(1,2**30)):continue
            assert all(0<=x<=y for x,y in zip(g,(0,1,2,5,5)))
            result.append((h,tuple(sorted(V)),g))
    result.sort()
    assert len(set(result))==len(result)
    projections=set((v,tuple(q for q in V if q in flags)) for v,V,g in result)
    assert len(projections)==(13 if a else 9)
    assert cases==(226 if a else 246)
    assert len(result)==(32 if a else 18) and len({v for v,V,g in result})==(6 if a else 7)
    print("feasible leaf cases",cases,"projected rows",len(projections),"full rows",len(result),"vectors",len(set(v for v,V,g in result)))
    return result

def smooth(i=0,x=1):
    primes=(2,)+labels
    if i==len(primes):
        yield x
        return
    while x<=262144:
        yield from smooth(i+1,x)
        x*=primes[i]

def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))

def sieve():
    nums=sorted(smooth())
    assert len(nums)==len(set(nums))==428
    paid=[q for q in (x-1 for x in nums) if q%6==1 and any(weights(q)) and prime(q)]
    assert [q for q in paid if q+1<=32768]==candidates[53]
    later=[q for q in paid if q+1>32768]
    assert later==[32911,49927,53503,57037,74623,76471,78607,102607,115327,117127,136951,
                   142357,184831,208657,237157,241603,245071,257791]
    return later

def allowed(g):
    return [q for q in sieve() if all(min(d,3)<=b for d,b in zip(weights(q),g))]

def tail(g):
    return prod(R(q-1,q+1) for q in allowed(g))*R(262143,262145)**sum(g)

def refined(a):
    flags=low if a else high
    free=R(49151,49152)*prod(Y(q) for q in (7,31,127,8191) if not a or q!=31)
    result=[]
    for h,V,g in extend(a):
        M=prod(p**u for p,u in zip(labels,h))
        r=R(2**(M.bit_length()+1),3*M)
        if free*prod(Y(q) for q in V)*tail(g)>r*(1+R(1,2**30)):continue
        assert g[0]==0 and (g[1]==0 or g[2]==0)
        assert sum(g)<=(2 if a else 1) and (a or 3391 in V)
        result.append((h,V,g))
    projections=set((v,tuple(q for q in V if q in flags)) for v,V,g in result)
    assert len(result)==(24 if a else 7)
    assert len(projections)==(11 if a else 6)
    assert len({v for v,V,g in result})==(4 if a else 5)
    print("at 262144 projected rows",len(projections),"full rows",len(result),"vectors",len(set(v for v,V,g in result)))
    return result

patches={(11, 17): {7: 570344, 13: 140688, 67: 31375, 103: 125500, 127: 4000, 211: 507813, 271: 563323, 421: 15625, 541: 126645, 823: 4000, 2143: 4000, 4327: 13158}, (11, 19): {7: 570344, 13: 140688, 67: 31712, 103: 125500, 151: 47023, 211: 507813, 271: 562960, 421: 15625, 541: 125920, 823: 4000, 1291: 15625, 2143: 14765, 4327: 7353, 4831: 504717, 8191: 504717, 9661: 9434, 16381: 9434}, (11, 17, 19): {7: 570344, 13: 140688, 43: 10328, 67: 31375, 103: 125500, 127: 4000, 151: 47023, 211: 507813, 271: 562750, 421: 15625, 541: 125500, 607: 502000, 631: 4000, 823: 4000, 1213: 4000, 1291: 15625, 2143: 4000, 4327: 4000, 4831: 504717, 6277: 507813, 8191: 504717, 9661: 9434, 10111: 4000, 12553: 15625, 16381: 9434}, (11, 17, 19, 53, 79): {7: 570344, 13: 140688, 67: 31375, 103: 125500, 127: 4000, 271: 562750, 541: 125500, 607: 502000, 823: 4000, 967: 502000, 1213: 4000, 1933: 4000, 2143: 4000, 4327: 4000, 8191: 502000, 10111: 4000, 16381: 4000}}

def coeff(mask,q):
    return R(patches[mask].get(q,edges.get(q,(10**6,))[0]),10**6)

def verify_coefficients():
    assert tuple(map(len,patches.values()))==(12,17,25,17)
    factors={k:[p for p in range(2,k+1) if k%p==0 and prime(p) and p not in labels+(2,)]
             for k in range(2,500,6) if k%5}
    for mask,table in patches.items():
        assert set(mask)<=set(labels)
        for q in table:
            c=coeff(mask,q)
            assert R(2,500)<=c<=R(edges[q][0],10**6)
            for k,out in factors.items():
                if any(k%p==0 for p in mask):continue
                if any(p<=q or p%6!=1 for p in out):continue
                parent=q*k-1
                if prime(parent):
                    assert 1+coeff(mask,parent)<=k*c
    print("All 71 coefficient replacements verified using trial division.")

def final(a):
    flags=low if a else high
    free=(7,127,8191) if a else (7,31,127,8191)
    output=[]
    for h,V,g in refined(a):
        M=prod(p**u for p,u in zip(labels,h))
        bound=R(2**(M.bit_length()+1),3*M)*(1+R(1,2**30))
        exhausted={p for p,x in zip(labels,g) if x==0}
        used=[mask for mask in patches if set(mask)<=exhausted]
        assert used
        def lower(mask):
            return prod((q-coeff(mask,q))/(q+1) for q in V+free)*R(49151,49152)*tail(g)
        if any(lower(mask)>bound for mask in used):continue
        assert sum(g)<=1 and g[0]==g[1]==g[4]==0
        assert 3391 in V or 13567 in V
        assert set((67,631,1087) if a else (151,157,271,2311,3391))<=set(V)
        output.append((h,V,g))
    projections={(v,tuple(q for q in V if q in flags)) for v,V,g in output}
    assert len(projections)==(6 if a else 2)
    assert len(output)==(10 if a else 2)
    assert {h for h,V,g in output}=={(0,3,3,3,2) if a else (0,5,3,2,1),(1,4,3,1,2)}
    print("projected rows",len(projections),"full assignments",len(output))
    return output


stronger={(11, 17, 53, 79): {7: 570323, 13: 140645, 67: 31290, 103: 125157, 127: 3189, 151: 46895, 211: 505862, 271: 563014, 421: 11724, 541: 126028, 823: 1250, 1087: 1250, 2143: 1250, 4327: 8224, 4831: 500625, 9661: 1250, 39877: 1250, 53887: 500625, 71881: 13158, 77977: 62500, 107773: 1250, 657703: 250000}, (11, 17, 19, 79): {7: 570323, 13: 140645, 67: 31290, 103: 125157, 127: 3215, 211: 505862, 271: 562579, 421: 11724, 541: 125157, 607: 500625, 631: 1250, 823: 1250, 1087: 1250, 1213: 1250, 2143: 1250, 4327: 1250, 10111: 1250, 39877: 9434, 53887: 500625, 71881: 9434, 77977: 62500, 107773: 1250, 834181: 500625, 872041: 2359, 955333: 1250, 1668361: 1250}}

def replace(mask,q):
    return R(stronger[mask].get(q,edges.get(q,(10**6,))[0]),10**6)

def verify_larger():
    assert tuple(map(len,stronger.values()))==(22,26)
    factors={k:[p for p in range(2,k+1) if k%p==0 and prime(p) and p not in labels+(2,)]
             for k in range(2,1600,6) if k%5}
    for mask,table in stronger.items():
        assert set(mask)<=set(labels)
        for q in table:
            c=replace(mask,q)
            assert R(2,1600)<=c<=R(edges.get(q,(10**6,))[0],10**6)
            for k,out in factors.items():
                if k*c>=2 or any(k%p==0 for p in mask):continue
                if any(p<=q or p%6!=1 for p in out):continue
                parent=q*k-1
                if prime(parent):
                    assert 1+replace(mask,parent)<=k*c
    print("All 48 additional coefficient replacements verified using trial division.")

def narrow(a):
    flags=low if a else high
    free=(7,127,8191) if a else (7,31,127,8191)
    data=[]
    for h,V,g in final(a):
        M=prod(p**u for p,u in zip(labels,h))
        bound=R(2**(M.bit_length()+1),3*M)*(1+R(1,2**30))
        exhausted={p for p,x in zip(labels,g) if x==0}
        def lower(mask):
            return prod((q-replace(mask,q))/(q+1) for q in V+free)*R(49151,49152)*tail(g)
        used=[mask for mask in stronger if set(mask)<=exhausted]
        assert used
        if any(lower(mask)>bound for mask in used):continue
        assert sum(g)==g[2]<=1
        data.append((h,V,g))
    assert len({(h,tuple(q for q in V if q in flags)) for h,V,g in data})==(5 if a else 1)
    assert len(data)==(6 if a else 1)
    assert len({h for h,V,g in data})==(2 if a else 1)
    print("at cutoff 1600, full assignments",len(data))
    return data


# Independent numerical check of the proposed catalogue and suffix walk.
# No assertion of catalogue completeness for actual n is made by this script.
from math import gcd
from collections import Counter

def catalog(a,V):
    unavailable=set(V)|set(labels)|{7,13,31,61,103,127}
    ids={}
    items=[]
    for p in range(7,58000,6):
        if p in unavailable or (a and p%11==10 and p not in (43,373)) or not prime(p): continue
        x=p+1
        c=pc(x,2)
        for s in (2,)+labels:x//=s**pc(x,s)
        # Strip each previously accepted prime at most once.
        required=0
        for q,bit in ids.items():
            if x==1:break
            if x%q==0:
                x//=q
                required |= bit
        if x==1:
            ids[p]=1<<len(items)
            items.append((p,c,required))
    return items

K=58000
H=2**20
floorSmall=R(K,K+1)
G=R(H,H+1)
assert (1+R(1,2**2048))**5 < 1+R(1,2**500)
assert (16*2**207)**512==2**108032 < 2**108544
assert all(2**20>p for p in labels)

def explore(a,v,V):
    items=catalog(a,V)
    M=prod(s**e for s,e in zip(labels,v))
    m=M.bit_length()
    U=R(M,2**m)*(R(122*32*62,121*31*61) if a else 1)
    cap=m-(20 if a else 14)
    high=U*(1+R(1,2**500))
    @lru_cache(None)
    def suffix(i,d):
        if i==len(items):return floorSmall**d
        p,c,_=items[i]
        skip=suffix(i+1,d)
        return skip if c>d else min(skip,R(p,p+1)*suffix(i+1,d-c))
    stats=Counter()
    maximum=0
    # State holds the unreduced numerator and denominator and an availability bit set.
    stack=[(0,cap,1,1,0)]
    while stack:
        i,d,num,den,available=stack.pop()
        stats['visited']+=1
        if num*U.denominator<=den*U.numerator:continue
        bound=suffix(i,d)*floorSmall**9
        if num*bound.numerator*high.denominator>den*bound.denominator*high.numerator:continue
        if i==len(items):
            stats['tested']+=1
            b=num*U.denominator
            b//=gcd(b,den*U.numerator)
            assert b==(U/R(num,den)).denominator
            adj=b<<(20*d)
            maximum=max(maximum,adj.bit_length())
            if adj>2**207 or (d>=1 and R(num,den)*floorSmall**(d-1)*G**10<=high):
                stats['remaining']+=1
            continue
        p,c,required=items[i]
        stack.append((i+1,d,num,den,available))
        if c<=d and required & available==required:
            stack.append((i+1,d-c,num*p,den*(p+1),(available^required)|(1<<i)))
    return len(items),stats['visited'],stats['tested'],maximum,stats['remaining']

def decode(items):
    result=[]
    for i,(p,c,required) in enumerate(items):
        result.append((p,c,[items[j][0] for j in range(i) if (required>>j)&1]))
    return result

def verify_catalogues():
    from ast import literal_eval
    from pathlib import Path
    raw=Path(__file__).with_name("EcliptaRows.lean").read_text()
    def read(name):
        return literal_eval(raw.split("def ecl"+name+" : List EclRow := ")[1].split("\n\n")[0])
    universal=decode(catalog(False,()))
    assert len(universal)==144 and universal==read("Universe")
    nums=[1]
    for p in (2,)+labels+tuple(x[0] for x in universal):
        old=list(nums)
        for x in old:
            while x*p<=K:
                x*=p
                nums.append(x)
    assert len(set(nums))==len(nums)==1467
    residues={y-1 for y in nums if y%6==2}
    assert len(residues)==525
    actual={p for p in residues if prime(p)}
    assert len(actual)==152
    forbidden={7,13,103,127,31,61}
    squares={p for p in actual if any((p+1)%(r*r)==0 for r in (37,43,67,73,157))}
    assert actual-forbidden-squares=={p for p,c,children in universal}
    print("Checked 1467 products and 144 universal candidates.")
    return read

if __name__=="__main__":
    read=verify_catalogues()
    verify_coefficients()
    verify_larger()
    print("Exploratory outside search: candidates, calls, viable, max adjusted bits, remaining")
    counts=[]
    for a in (True,False):
        for j,(v,V,g) in enumerate(narrow(a),1):
            assert decode(catalog(a,V))==read(("Low" if a else "High")+str(j))
            r=explore(a,v,V)
            counts.append(r)
            print("low" if a else "high",j,*r)
    assert [r[0] for r in counts]==[66,73,73,73,44,46,75]
    assert (sum(r[1] for r in counts),sum(r[2] for r in counts),max(r[3] for r in counts))==(16718,781,200)
    assert all(r[4]==0 for r in counts)
