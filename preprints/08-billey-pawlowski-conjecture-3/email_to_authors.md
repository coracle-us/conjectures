To: Sara C. Billey <billey@math.washington.edu>, Brendan Pawlowski <br.pawlowski@gmail.com>
Subject: Counterexample in S_12 to Conjecture 3 (OEIS A224287 / arXiv:2506.21064 Conjecture 4.152)

Dear Professors Billey and Pawlowski,

I am writing to share a counterexample in $S_{12}$ to Conjecture 3 of your paper "Permutation patterns, Stanley symmetric functions, and generalized Specht modules" (J. Combin. Theory Ser. A 127 (2014), 85-120; also OEIS A224287 and Conjecture 4.152 of "Introduction to the Cohomology of the Flag Variety", arXiv:2506.21064).

Consider the involution
$$w = (4,5,6,1,2,3,11,12,9,10,7,8) = 456123 \oplus 563412 \in S_{12}.$$

1. **Non-multiplicity-freeness of $w$:** Since $F_{456123} = s_{(3,3,3)}$ and $F_{563412} = s_{(4,4,2,2)}$, we have $F_w = s_{(3,3,3)} s_{(4,4,2,2)}$, in which the self-conjugate staircase $s_{(6,5,4,3,2,1)}$ occurs with coefficient $2$. Explicitly, reading columns bottom-to-top from left to right gives two distinct Edelman-Greene tableaux of shape $(6,5,4,3,2,1)$:
   - $T_L$ (columns top-down): $[1,2,3,7,8,10]$, $[2,3,4,9,11]$, $[3,4,5,10]$, $[7,8,11]$, $[8,9]$, $[10]$
   - $T_R$ (columns top-down): $[1,2,3,7,8,10]$, $[2,3,4,8,9]$, $[3,4,5,11]$, $[7,9,10]$, $[8,11]$, $[10]$

2. **All proper patterns ($k \le 11$) are multiplicity-free:** Every pattern of $w$ has the form $a(r,c) \oplus b(x,y,z)$ with $r,c \le 3$ and $x,y,z \le 2$. For $r+c+x+y+z \le 11$, any Edelman-Greene tableau splits cleanly across the direct-sum boundary $p = r+c$, and every resulting proper configuration is multiplicity-free. (In particular, $w$ avoids all 189 minimal patterns of sizes 6-11 listed on your companion page.)

We have written a short note detailing the counterexample and proof (attached; Zenodo DOI `10.5281/zenodo.24938156`: https://doi.org/10.5281/zenodo.24938156), and formalized the complete disproof end-to-end in Lean 4.33.1 + Mathlib (1,997 lines, zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]`):
- Left to Solve PR #186861: https://github.com/lefttosolve2/open-math-agents/pull/186861

We hope this is helpful for updating the OEIS A224287 entry and your forthcoming Handbook chapter (arXiv:2506.21064).

Best regards,
Jon McBee
Independent Researcher (Coracle)
jon@coracle.us
https://orcid.org/0009-0000-7524-4470
