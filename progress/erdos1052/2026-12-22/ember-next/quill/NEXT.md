# Next target from Astra | Exclude the factor seven

This is a proof plan at the Quill checkpoint. The density and uniqueness theorems are separate. No result here assumes the proposed exclusion.

Let an exceptional pair have e=7v, u=|e−2j|, s=⌊log₂ e⌋. Put B=2^u, T=2^v, U=T+1, R=2^((v+u)/2), H=RT³. Both u and v are odd, so R²=BT. With q,x,P from the [Poppy record](../poppy/PoppyRecord.lean) set Y=(x+q)/2. Then

    Y²+B=qY+qH,   Pd(H+Y)=H²+B=B(2^e+1).

We have U ∣ 2^e+1 and U is coprime to Pd since P is a power of two and d is prime and larger than U. Thus U ∣ H+Y. Since U ∣ H+R we can write Y=R+Ua once Y≥R is shown.

Take M=2^max(u,m). From 146u<e, 65536≤e and 2m≤u+s one gets 7M≤R and 64M⁵R<T. Therefore Y>3RT and a>R. Substitution and division by U give

    Ua² + 2Ra+B+qRT = qa+qR(T²+1).

Consequently a² ≤ qRT and 2Ra+B ≡ qa+3qR modulo U. Multiply by 2R+q and use R² ≡ −B to deduce

    (4B+q²)a+3q²R ≡ 2BR+7Bq    modulo U.

The right side is smaller than the left, which is bounded above by 8M²a < T. This would preclude an exception at any multiple of seven, with no width restriction. The remaining question is how to use higher powers of U for other small factors of e.
