"""Check the numerical transitions at extreme sizes with exact integers."""

if not __debug__:
    raise SystemExit("Run with assertions enabled")


def log(x):
    return x.bit_length()-1


def ivy(m):
    return 16*29**m//21**m


def quill(m):
    return 2**23*40**m//33**m


assert (2**23*(2**24+272))**18<2**847
assert 40**18 < 2**5*33**18
assert 2700**2*128**3 < 2**44
trials=[0,0]
for a in list(range(5,70))+[80,127,128,251,512,1024,2048,4096]:
    # Smallest R of a-bit length makes the fourth-power bound strictest.
    R=2**(a-1)
    lo=a-2
    for i,C in enumerate([ivy,quill]):
        for l in sorted({1,2,C(lo)//2,2**log(C(lo)),C(lo)}):
            hi=2*lo+2+log(l)
            for m in [lo,hi-1,hi]:
                s=l*(34*a+2*C(m))
                if i==0:
                    assert l*l<=128*R
                    assert C(m)**2<=256*R*R*l
                    assert s**4<2**44*R**7
                else:
                    assert 18*log(l)<=404+5*a
                    assert 18*log(s)<=826+15*a+5*log(l)
                    assert 324*log(s)<=16888+295*a
                trials[i]+=1
for a in range(5,10001):
    assert 324*log(16*a+39)<=16888+295*a
    assert 16*a+40 <= 2**((16888+295*a)//324+1)
print(trials[0],"Ivy bounds,",trials[1],"Quill bounds, 9996 precision boundaries")
