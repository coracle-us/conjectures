# OEIS A206198 Update Draft

Ready-to-paste `%C`, `%F`, and `%H` entries for [OEIS A206198](https://oeis.org/A206198):

```text
%C A206198 Colin Barker's 2018 conjectured g.f. and recurrence a(n) = 100*a(n-3) for n > 7 were proved in Dec 2026 by Jon McBee (Zenodo preprint DOI:10.5281/zenodo.24938332, with end-to-end formal verification in Lean 4.33.1 + Mathlib, receipt #55739). For m = n + 1 >= 7, valid arrays split symmetrically into anti-diagonal and main-diagonal interior regimes with period-3 constant diagonal bands, giving the closed formula a(n) = 2*(2*25792*w(m-6)*w(m-7) + 876*w(m-5)^2), where w(0)=1, w(1)=3, w(2)=w(3)=10, and w(d)=10*w(d-3) for d >= 4.
%F A206198 G.f.: 4*x*(64 + 265*x + 1284*x^2 + 1830*x^3 + 3234*x^4 - 7224*x^5 - 5440*x^6) / (1 - 100*x^3) (proved; formerly conjectured by Colin Barker, Jan 18 2018).
%F A206198 a(n) = 100*a(n-3) for n > 7 (proved).
%F A206198 a(n) = 2*(2*25792*w(n-5)*w(n-6) + 876*w(n-4)^2) for n >= 6, where w(0)=1, w(1)=3, w(2)=10, w(3)=10, and w(d)=10*w(d-3) for d >= 4.
%H A206198 Jon McBee, <a href="https://doi.org/10.5281/zenodo.24938332">Proof of Colin Barker's Conjecture for OEIS A206198</a>, Zenodo (2026), and <a href="https://lefttosolve.com/r/55739">Lean 4.33.1 formal proof (receipt #55739)</a>.
```
