# OEIS Update Drafts (`A207042`–`A207050`, $q = 3$)

*(Indexing note: In R. H. Hardin's `A207050` array, column `k = R - 1` and row `n = C - 1` record the count `T_3(R, C)` of `(n+1) x (k+1)` arrays over `{0, 1, 2}` with every `2x3` and `3x2` subblock having exactly one clockwise edge increase, symmetric under transpose `T_3(R, C) = T_3(C, R)`.)*

---

## 1. OEIS `A207050` (Master 2D Array, `0..2` arrays)

```text
%C A207050 For R = k + 1 >= 5 and C = n + 1 >= R + 9 (i.e. n > k + 8), T_3(R, C) = 4*T_3(R, C-3), with sharp final transient T_3(R, R+8) - 4*T_3(R, R+5) = 6*w_3'(R-3)^2 > 0, where w_3'(0)=w_3'(1)=1, w_3'(2)=2, and w_3'(d)=4*w_3'(d-3) for d >= 3 (Jon McBee, Dec 2026). For R >= 6 and C >= R + 6 (and R = 5, C >= 14), T_3(R, C) = 4^(floor(R/3) + floor(C/3) - 7) * K_2(3)[R mod 3, C mod 3] with symmetric K_2(3) = [[327744, 500832, 895104], [500832, 785280, 1264512], [895104, 1264512, 2362368]]. Conversely, for R <= 4 (k <= 3), T_3(R, C)/4^(C/3) -> infinity, so no 4*T_3(R, C-3) threshold exists.
%F A207050 T(n, k) = 4*T(n-3, k) for k >= 4 and n > k + 8 (proved).
%F A207050 T(n, k) = 4^(floor((k+1)/3) + floor((n+1)/3) - 7) * K_2(3)[(k+1) mod 3, (n+1) mod 3] for k >= 5, n >= k + 6 (and k = 4, n >= 13), with symmetric K_2(3) as above (proved).
%F A207050 T(k+8, k) - 4*T(k+5, k) = 6*w_3'(k-2)^2 for k >= 4 (proved).
```

---

## 2. OEIS `A207046` (`k = 4`, `(n+1) x 5` arrays, `R = 5`)

```text
%C A207046 The empirical recurrence a(n) = 4*a(n-3) for n > 12 (C = n+1 >= 14) is proved unconditionally via an exact 472-state S_1-quotient transfer-matrix vector fixed point v_C = 4*v_{C-3} for C = 14, 15, 16, with final transient a(12) - 4*a(9) = 24 (Jon McBee, Dec 2026).
%F A207046 a(n) = 4*a(n-3) for n > 12 (proved).
%F A207046 G.f.: 6*x*(236 + 197*x + 212*x^2 - 570*x^3 - 220*x^4 - 42*x^5 + 28*x^6 + 53*x^7 + 68*x^8 + 56*x^9 + 24*x^10 + 4*x^11) / (1 - 4*x^3) for n >= 1 (proved).
```

---

## 3. OEIS `A207047` (`k = 5`, `(n+1) x 6` arrays, `R = 6`)

```text
%C A207047 By global AD/MD interior dichotomy and pure-AD belt decoupling (E_B(3) = 26, E_A(3) = 148), a(n) = 4*a(n-3) holds for all n > 13 (C = n+1 >= 15), with sharp final transient a(13) - 4*a(10) = 96 (Jon McBee, Dec 2026).
%F A207047 a(n) = 4*a(n-3) for n > 13 (proved).
%F A207047 G.f.: 3*x*(1457 + 748*x + 698*x^2 - 4692*x^3 - 1344*x^4 - 264*x^5 + 40*x^6 + 144*x^7 + 274*x^8 + 304*x^9 + 368*x^10 + 192*x^11 + 32*x^12) / (1 - 4*x^3) for n >= 1 (proved).
```

---

## 4. OEIS `A207048` (`k = 6`, `(n+1) x 7` arrays, `R = 7`)

```text
%C A207048 By global AD/MD interior diamond rigidity and pure-AD belt decoupling, a(n) = 4*a(n-3) holds for all n > 14 (C = n+1 >= 16), with sharp final transient a(14) - 4*a(11) = 96 (Jon McBee, Dec 2026).
%F A207048 a(n) = 4*a(n-3) for n > 14 (proved).
%F A207048 G.f.: 6*x*(2231 + 787*x + 568*x^2 - 8118*x^3 - 1884*x^4 - 320*x^5 - 24*x^6 + 32*x^7 + 208*x^8 + 324*x^9 + 512*x^10 + 656*x^11 + 192*x^12 + 16*x^13) / (1 - 4*x^3) for n >= 1 (proved).
```

---

## 5. OEIS `A207049` (`k = 7`, `(n+1) x 8` arrays, `R = 8`)

```text
%C A207049 The empirical recurrence a(n) = 4*a(n-3) for n > 15 (C = n+1 >= 17) is proved unconditionally via global AD/MD interior diamond rigidity and pure-AD belt decoupling, with sharp final transient a(15) - 4*a(12) = 384 (Jon McBee, Dec 2026).
%F A207049 a(n) = 4*a(n-3) for n > 15 (proved).
%F A207049 G.f.: 3*x*(13863 + 3194*x + 1950*x^2 - 52404*x^3 - 8192*x^4 - 1400*x^5 - 224*x^6 - 160*x^7 + 192*x^8 + 896*x^9 + 1696*x^10 + 2176*x^11 + 1792*x^12 + 768*x^13 + 128*x^14) / (1 - 4*x^3) for n >= 1 (proved).
```

---

## 6. Note on $q = 3$ Diagonal and Small-$R$ Slices (`A207042`–`A207045` block)

- **Diagonal $R = C = n+1$ (`A207042`):** For $n \ge 5$ ($R \ge 6$), $a(n) = 2(114\,w_3'(n-3)^2 + 2016\,w_3'(n-4)\,w_3'(n-5))$, so $a(n) = 16\,a(n-3)$ holds unconditionally for all $n > 7$ ($R \ge 9$), with initial terms ($n = 1..8$): `81, 270, 750, 2244, 4944, 11712, 35904, 79104`.
- **Small widths $R = 2, 3, 4$ (`A207043`–`A207045`):**
  - $R = 2$: $T_3(2, C) = 2\,T_3(2, C-1) + T_3(2, C-2) + 8\,T_3(2, C-3) - 2\,T_3(2, C-4)$ ($C \ge 7$, $\lambda \approx 3.091$, $\lambda^3 > 4$).
  - $R = 3$: $T_3(3, C) = 2\,T_3(3, C-2) + 5\,T_3(3, C-3) - T_3(3, C-4) - T_3(3, C-5)$ ($C \ge 9$, $\lambda \approx 2.025$, $\lambda^3 > 4$).
  - $R = 4$: $T_3(4, C) = 4\,T_3(4, C-3) + T_3(4, C-4)$ for all $C \ge 13$ (proved via $147$-state $S_1$-quotient vector fixed point).
