# Five statements about subtraction and reversal

These are the original mathematical statements of this investigation. They are proposed here for review. None is quoted as an existing conjecture.

## Definitions for I–III and V

The nonnegative integers include 0. For a finite set $S$ of positive integers, an ordinary normal-play move from heap $x$ subtracts any $s\in S$ with $s\le x$. There is no pass. Let $\operatorname{mex}$ mean the least nonnegative integer absent from a set. A function $g$ from nonnegative integers to nonnegative integers satisfies the game recurrence if, for every $x\ge 0$,

$$g(x)=\operatorname{mex}\{g(x-s):s\in S,\ s\le x\}.$$

Given $g$, put $R(x)=\operatorname{mex}\{g(x+s):s\in S\}$. A period $p$ means a positive integer with $g(x+p)=g(x)$ for every $x\ge0$. A word denotes a string of single digits beginning at index 0, an exponent denotes concatenation of that many copies, and infinite repetition starts at heap 0.

## I. Three moves

For every integer $m\ge1$, take $S=\{2,4m+1,4m+2\}$ with exactly these members. The infinite repetition of

$$(0011)^m(0213)^m021$$

is the unique function satisfying the recurrence. It has period $8m+3$ and $R(x)=g(x)$ at every heap.

## II. A subfamily with prescribed reverse values

For integers $1\le t\le m$, put

$$S=\{2,4m+1,4m+2,4(m+t)-1\},\qquad p=8m+4t.$$

The four listed moves are positive and strictly increasing. The infinite repetition of

$$(0011)^m(0213)^t(2233)^m$$

is the unique function satisfying the recurrence. It has period $p$. For every positive $D$ such that $g(x)=0\iff g(x+D)=0$ at every nonnegative $x$, one has $p\le D$.

For the least nonnegative residue $r=x\bmod p$, take $H=\{4j-1:m\le j<m+t\}$ and $K=\{4j+1:m\le j<m+t\}$, with integer $j$.

* If $r\in H$, then $g(x)\ne0$ and $R(x)=0$.
* If $r\in K$, then $g(x)=2$ and $R(x)=1$.
* Otherwise $R(x)=g(x)$.

No nonnegative $x$ has $g(x+s)=0$ for all $s\in S$. No $x\ge4(m+t)-1$ has $g(x-s)=0$ for all $s\in S$.

## III. An arbitrary new largest move

For every pair of integers $m\ge1$, $d>4m+2$, write

$$b=4m+1,\quad c=4m+2,\quad L=8m+3,\quad u=(d-c-1)\bmod L,\quad 0\le u<L.$$

For $S=\{2,b,c,d\}$ there exists a unique function $g$ satisfying the recurrence. It has period $p$ given below.

$$p=\begin{cases}
L & u\equiv2\pmod4\text{ or }u=8m+1,\\
d+c & u\equiv1\pmod4\text{ and }u\ne8m+1,\\
d+b & u\equiv0\text{ or }3\pmod4.
\end{cases}$$

For every positive $D$ such that $g(x)=0\iff g(x+D)=0$ at every nonnegative $x$, one has $p\le D$. All three equivalences hold, where $g_3$ is the word function specified in I.

$$g=g_3\ \iff\ [u\equiv2\pmod4\ \text{or}\ u=8m+1].$$

$$[\forall x\ge0,\ R(x)=g(x)]\ \iff\ u\not\equiv0\pmod4.$$

$$[\forall x\ge0,\ (g(x)=0\iff R(x)=0)]\ \iff\ [u\not\equiv0\pmod4\ \text{or}\ u=8m].$$

## IV. A count on any periodic zero set

Let $s_1,s_2,s_3,s_4$ be arbitrary nonnegative integers. They need not be distinct. Let $g:\mathbb Z\to\mathbb N_0$ be periodic with positive integer period $p$. Define

$$A(x)=\#\{i:g(x+s_i)=0\},\qquad B(x)=\#\{i:g(x-s_i)=0\},$$

counting indices $i\in\{1,2,3,4\}$ separately even when shifts coincide modulo $p$. Assume for every integer $x$ that $g(x)=0\iff B(x)=0$. Every count below is over $0\le x<p$. Write $N_j(F)=\#\{x:F(x)=j\}$,

$$h=\#\{x:A(x)=0,\ g(x)\ne0\},\qquad e=\#\{x:A(x)=4,\ B(x)\ne4\}.$$

Then $B(x)=4\Rightarrow A(x)=4$ and $g(x)=0\Rightarrow A(x)=0$ for every integer $x$. Moreover,

$$N_3(B)-N_3(A)=h+3e,$$

$$N_3(B)=N_3(A)\ \iff\ [\forall x\in\mathbb Z,\ (g(x)=0\iff A(x)=0)].$$

## V. Number of incorrect reverse zeros

Take any integers $m\ge1$ and $d>4m+2$, with $S,b,c,L,u,p$ as defined in III. Let $g$ be any function satisfying the game recurrence for this $S$. Let

$$h=\#\{x:0\le x<p,\ g(x)\ne0,\ g(x+s)\ne0\ \text{for every }s\in S\}.$$

Then

$$h=\begin{cases}
\min\{u/4+1,2m-u/4\}&u\equiv0\pmod4,\\
0&\text{otherwise}.
\end{cases}$$

Furthermore $12h\le p$, and $12h=p$ if and only if $d+1=8m$.
