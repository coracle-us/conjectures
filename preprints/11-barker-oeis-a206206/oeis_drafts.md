# OEIS Update Drafts (`A206206`, `A206202`–`A206205`) & Reviewer Reply Note

*(Indexing note: In R. H. Hardin's `A206206` array, column `k = R - 1` and row `n = C - 1` record the count `T(R, C)` of `(n+1) x (k+1)` arrays over `{0,1,2,3}` with every `2x3` and `3x2` subblock having exactly one clockwise edge increase, symmetric under transpose `T(R,C) = T(C,R)`.)*

---

## 1. OEIS `A206206` (Master 2D Array)

```text
%C A206206 For R = k + 1 >= 6 and C = n + 1 >= R + 8 (i.e. n >= k + 8), T(n,k) = 10^(floor(R/3) + floor(C/3) - 7) * K_2[R mod 3, C mod 3] where K_2 = [[124641664, 249152672, 729156800], [249152672, 519714752, 1132733728], [729156800, 1132733728, 3399739520]] is symmetric (Jon McBee, Dec 2026). Consequently T(n,k) = 10*T(n-3,k) holds for all k >= 5 and n > k + 10 (not n > k + 5, which fails on the entire transient strip k + 6 <= n <= k + 10, with final transient T(k+10,k) - 10*T(k+7,k) = 32*w'(k-4)^2 > 0 where w'(0)=w'(1)=1, w'(2)=3, w'(d)=10*w'(d-3) for d >= 3). Conversely, for k <= 4 (R <= 5), T(n,k)/10^(n/3) -> infinity, so no 10*T(n-3,k) threshold exists.
%F A206206 T(n,k) = 10*T(n-3,k) for k >= 5 and n > k + 10 (proved).
%F A206206 T(n,k) = 10^(floor((k+1)/3) + floor((n+1)/3) - 7) * K_2[(k+1) mod 3, (n+1) mod 3] for k >= 5 and n >= k + 8, with symmetric K_2 as above (proved).
%F A206206 T(k+10,k) - 10*T(k+7,k) = 32*w'(k-4)^2 for k >= 5, where w'(0)=w'(1)=1, w'(2)=3, w'(d)=10*w'(d-3) for d >= 3 (proved).
```

---

## 2. OEIS `A206202` (`k = 4`, `(n+1) x 5` arrays, `R = 5`)

```text
%C A206202 Unlike columns k >= 5 (R >= 6), no threshold n_0 exists with a(n) = 10*a(n-3) for n > n_0: because 6x6 interior diagonal rigidity fails vertically at width 5, explicit AD <-> MD bridges (such as a 5x7 transition array) yield 300,001 self-returns in 18 steps from the AD(0->1) strip (modulo cyclic value shift), giving a(36*N + 1) >= 4*(10^12 + 300000)^N and a(n)/10^(n/3) -> infinity (Jon McBee, Dec 2026). Direct DP confirms the empirical recurrence a(n) = 10*a(n-3) + a(n-9) holds identically for 19 <= n <= 34 (C = 20..35), with T(5,19) - 10*T(5,16) - T(5,10) = -72.
```

---

## 3. OEIS `A206203` (`k = 5`, `(n+1) x 6` arrays, `R = 6`)

```text
%C A206203 Using the two-cell interior AD/MD dichotomy on row 2 (since single-cell AD(2,2) and MD(2,2) overlap on constant 3-blocks), valid grids decouple cleanly for C = n+1 >= 14 into period-3 anti-diagonal bands and corner triangles, proving a(n) = 10*a(n-3) for all n > 15, with final transient a(15) - 10*a(12) = 32 (Jon McBee, Dec 2026).
%F A206203 a(n) = 10*a(n-3) for n > 15 (proved).
%F A206203 G.f.: 4*x*(7431 + 5644*x + 6850*x^2 - 56768*x^3 - 26706*x^4 - 9378*x^5 + 2932*x^6 + 9256*x^7 + 27612*x^8 + 38112*x^9 + 50016*x^10 + 40496*x^11 + 12600*x^12 + 656*x^13 + 8*x^14) / (1 - 10*x^3) (proved for n >= 1, C = n+1 >= 2).
```

---

## 4. OEIS `A206204` (`k = 6`, `(n+1) x 7` arrays, `R = 7`)

```text
%C A206204 The empirical recurrence a(n) = 10*a(n-3) for n > 16 is proved unconditionally via global AD/MD interior diamond rigidity and boundary belt decoupling, with sharp final transient a(16) - 10*a(13) = 288 (Jon McBee, Dec 2026).
%F A206204 a(n) = 10*a(n-3) for n > 16 (proved).
%F A206204 G.f.: 4*x*(29271 + 16992*x + 15200*x^2 - 265280*x^3 - 110798*x^4 - 30824*x^5 - 4138*x^6 + 4660*x^7 + 44120*x^8 + 116452*x^9 + 267720*x^10 + 433872*x^11 + 137616*x^12 + 22968*x^13 + 1968*x^14 + 72*x^15) / (1 - 10*x^3) (proved for n >= 1, C = n+1 >= 2).
```

---

## 5. OEIS `A206205` (`k = 7`, `(n+1) x 8` arrays, `R = 8`)

```text
%C A206205 By global AD/MD interior diamond rigidity and boundary belt decoupling, a(n) = 10*a(n-3) holds for all n > 17, with sharp final transient a(17) - 10*a(14) = 3200 (Jon McBee, Dec 2026).
%F A206205 a(n) = 10*a(n-3) for n > 17 (proved).
%F A206205 G.f.: 4*x*(117242 + 48202*x + 36302*x^2 - 1087946*x^3 - 303668*x^4 - 92858*x^5 - 27180*x^6 - 31480*x^7 + 32420*x^8 + 239600*x^9 + 663840*x^10 + 963800*x^11 + 839520*x^12 + 446720*x^13 + 141432*x^14 + 19680*x^15 + 800*x^16) / (1 - 10*x^3) (proved for n >= 1, C = n+1 >= 2).
```

---

## 6. Concise Reply Note to Andrew Howroyd (`A206198` / `A206206`)

> Hi Andrew,
>
> Thank you for looking over the `A206198` proof and the rectangular extensions in `A206206`. We have now completed the full two-variable theorem (and Lean 4.33.1 formalization) for `A206206` ($T(R, C)$ with $k = R - 1$, $n = C - 1$, $T(R,C) = T(C,R)$):
>
> 1. **Sharpness of `n > k + 10` (`C >= R + 11`):** The earlier `n > k + 5` comment on `A206206` fails across all $n \in [k+6, k+10]$ ($s = C - R \in \{6,7,8,9,10\}$). The asymptotic closed form $T(R,C) = 10^{\lfloor R/3 \rfloor + \lfloor C/3 \rfloor - 7} K_2[R\bmod 3, C\bmod 3]$ (with symmetric $3\times 3$ $K_2$) actually locks in at $C \ge R + 8$, so $T(R,C) = 10\,T(R,C-3)$ holds for all $C \ge R + 11$ ($n > k + 10$), while at $C = R + 10$ the two-block overlap between the left and right ends in $T(R, R+7)$ produces the exact positive transient $T(R, R+10) - 10\,T(R, R+7) = 32\,w'(R-5)^2$ (`32, 288, 3200, 3200` for $R = 6,7,8,9$).
> 2. **Width boundary `R >= 6` vs `R <= 5`:** Width $R = 6$ (`A206203`) is the exact boundary where $6\times 6$ interior rigidity applies (requiring two adjacent interior cells `AD(2,2) /\ AD(2,3)` for disjointness), whereas for $R \le 5$ explicit `AD <-> MD` bridges (such as a $5\times 7$ transition at $R=5$, `A206202`) drive $T(R,C)/10^{C/3} \to \infty$.
> 3. **Cross-row equalities:** Symmetry $K_2^T = K_2$ explains all cross-row equalities ($T(6,19) = T(7,18)$, $T(7,20) = T(8,19)$, $T(6,20) = T(8,18)$, $T(8,21) = 100\,T(6,17)$) cleanly.
>
> Best,  
> Jon McBee
