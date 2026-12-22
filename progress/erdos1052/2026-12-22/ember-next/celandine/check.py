"""Verify the two run formulas and the final carry for resonant parameters."""
def ord2(n):
    assert n > 0
    return (n & -n).bit_length()-1

early = late = 0
for v in range(4, 77, 4):
    V, U = 1 << v, 1 << (v-1)
    u = 2*v-1
    G, J = U**3//4, 1+2*U*U-U
    for a in set(range(512)) | {U*b for b in range(64)} | {1 << i for i in range(v)}:
        t = U-1+V*a
        z = 1+V*t
        w = max(4*v, 3*z.bit_length())
        W = 1 << w
        Y = 2*W*31-z
        P = 4*W*Y+z*z-1
        assert P%(2*V) == 0 and (Y+1)%V == 0
        S, T = P//(2*V), Y//V
        assert S == t+U*t*t+(W//V)*2*Y
        assert T+1+t == (2*W//V)*31
        if a%U:
            i = ord2(a)
            X = (V*a-1)%(1 << u)
            assert ord2(X+1) == v+i
            assert (Y >> (u-1))%2 == 0 and ord2((Y >> u)+1) == i+1
            assert (v+i)%4 or (i+1)%4
            early += 1
        else:
            assert 0 < J <= G
            assert (S+T+J)%(16*G) == 4*G
            assert (S+T+J)//G-S//G-T//G in (1, 2)
            late += 1
assert early and late
print(early, "run conflicts and", late, "last carry identities")
