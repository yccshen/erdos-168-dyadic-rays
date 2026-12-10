# Irrationality along dyadic rays for a three-colour minimum observable

**Author: Chucheng Yang**

## Abstract

We define a binary observable $\varepsilon$ from a corrected three-colour count of lattice points $2^u3^v\le x$. For every real $t\ge1$, the sequence $a_j=\varepsilon(2^j t)$, $j\ge1$, has frequency of ones $1/3$ and is not eventually periodic. Hence $U(t)=\sum_{j\ge1}a_j2^{-j}$ is irrational. The proof uses an elementary doubling recurrence and uniform frequency estimates for irrational rotations. It does not depend on an exact finite-cover theorem for the original extremal problem, and it does not prove irrationality of the extremal density in Erdős Problem 168.

## Definitions

All colour indices are elements of $\mathbb Z/3\mathbb Z$, and $e_r$ denotes the standard basis vector in colour $r$. For real $x\ge1$, define
$$
N_r(x)=\#\{(u,v)\in\mathbb Z_{\ge0}^2:2^u3^v\le x,\ u-v\equiv r\pmod3\},
$$
and let $N(x)=(N_0(x),N_1(x),N_2(x))$. Thus colour $r$ is determined by $u-v\bmod3$.

Every $x\ge1$ has a unique decomposition
$$
x=2^ny,\qquad n=\lfloor\log_2x\rfloor\in\mathbb Z_{\ge0},\qquad 1\le y<2.
$$
Define the correction vector
$$
\delta(x)=
\begin{cases}
e_n,&1\le y<3/2,\\
e_{n+1},&3/2\le y<27/16,\\
0,&27/16\le y<2,
\end{cases}
$$
where basis-vector indices are read modulo $3$. In particular, $y=3/2$ belongs to the second branch, while $y=27/16$ belongs to the zero branch. Put
$$
M(x)=N(x)-\delta(x),\qquad L(x)=\min_rM_r(x),
$$
and define the deviation of the minimum from the mean by
$$
d(x)=L(x)-\frac13\sum_rM_r(x).
$$

For $x\ge2$, let
$$
b(x)=\lfloor\log_3x\rfloor,\qquad h(x)=(b(x)+1)\bmod3\in\{0,1,2\},
$$
and
$$
S_h=\{-1-k\bmod3:0\le k<h\}.
$$
Thus $S_0=\varnothing$, $S_1=\{-1\}$, and $S_2=\{-1,-2\}$. Let $\arg\min_rM_r(x/2)$ be the set of **all** colours attaining the minimum. Define
$$
\varepsilon(x)=
\begin{cases}
1,&x\ge2\text{ and }\arg\min_rM_r(x/2)\subseteq S_{h(x)},\\
0,&\text{otherwise}.
\end{cases}
$$
In particular, $\varepsilon(x)=0$ for $1\le x<2$. Since the set of minimizing colours is nonempty, $h(x)=0$ also forces $\varepsilon(x)=0$. This $\varepsilon$ is an auxiliary observable, not an increment of the original finite optimum.

For fixed $t\ge1$, write
$$
a_j(t)=\varepsilon(2^j t),\qquad U(t)=\sum_{j\ge1}a_j(t)2^{-j}.
$$

## Theorem

For every real $t\ge1$,
$$
\lim_{n\to\infty}\frac1n\sum_{j=1}^na_j(t)=\frac13,
$$
and the binary word $(a_j(t))_{j\ge1}$ is not eventually periodic. Consequently, $U(t)$ is irrational.

## Proof

### 1. The doubling recurrence

Let $P$ be the colour rotation $Pe_r=e_{r+1}$. For $x\ge2$, mapping $(u,v)$ to $(u-1,v)$ on the part with $u\ge1$ gives
$$
N(x)=PN(x/2)+V(x),
$$
where $V(x)$ counts the new axis column $u=0$:
$$
V_r(x)=\#\{0\le v\le b(x):-v\equiv r\pmod3\}.
$$
Doubling increases $n$ by one and leaves $y$ unchanged, so the correction rotates in the same way:
$$
\delta(x)=P\delta(x/2).
$$

Write
$$
b(x)+1=3q+h(x),\qquad q\in\mathbb Z_{\ge0}.
$$
The new column consists of $q$ complete colour cycles followed by the $h(x)$ colours $0,-1,\ldots,1-h(x)$. Therefore
$$
M(x)=PM(x/2)+q\mathbf1+\sum_{k=0}^{h(x)-1}e_{-k},
$$
where $\mathbf1=(1,1,1)$ and the empty sum is zero.

Set $g_r=M_r(x/2)-L(x/2)\in\mathbb Z_{\ge0}$. After rotating the new-column increments back to the old colour coordinates, the extra units occur precisely on $S_{h(x)}$. Hence
$$
L(x)-L(x/2)
=q+\min_r\bigl(g_r+\mathbf1_{\{r\in S_{h(x)}\}}\bigr).
$$
At least one $g_r$ is zero, and every nonminimizing colour has $g_r\ge1$ because the counts are integers. The displayed minimum is one exactly when every old minimizing colour belongs to $S_{h(x)}$; if even one minimizer lies outside, the minimum is zero. Thus
$$
\min_r\bigl(g_r+\mathbf1_{\{r\in S_{h(x)}\}}\bigr)=\varepsilon(x),
$$
including all ties and the case $h(x)=0$. Meanwhile, the mean coordinate increases by $q+h(x)/3$. Subtracting the two increments gives
$$
\boxed{d(x)-d(x/2)=\varepsilon(x)-\frac{h(x)}3.}\tag{1}
$$

### 2. An elementary rotation-frequency lemma

For $\beta\in\mathbb R$, let $\{\beta\}$ denote its fractional part. We use the following uniform form of the standard rotation-frequency fact, and prove it here for completeness.

**Lemma.** If $\omega$ is irrational and $J\subset\mathbb R/\mathbb Z$ is a half-open interval, then uniformly in the initial phase $z$,
$$
\frac1m\#\{0\le j<m:\{z+j\omega\}\in J\}\longrightarrow |J|
$$
as $m\to\infty$, where $|J|$ is the interval length.

By Dirichlet's pigeonhole argument, for every $Q$ there are integers $p_0$ and $1\le q_0\le Q$ with $|q_0\omega-p_0|\le1/Q$. After reducing $p_0/q_0$ to a coprime fraction $p/q$, we obtain
$$
\left|\omega-\frac pq\right|\le\frac1{q^2}.
$$
Such coprime denominators $q$ can be taken arbitrarily large; otherwise these approximations would force $\omega$ to be rational.

Fix such $p,q$ and consider any orbit block of length $q$, starting at an arbitrary phase $\zeta$. For $0\le j<q$, the circular distance between $\{\zeta+j\omega\}$ and the grid point $\{\zeta+jp/q\}$ is less than $1/q$. Because $p$ and $q$ are coprime, the grid points visit every $q$-grid position once, so their number in $J$ differs from $q|J|$ by at most one. Only grid points within distance $1/q$ of an endpoint can change membership; there are at most three near each endpoint. Consequently, the true block count differs from $q|J|$ by at most $7$, uniformly in $\zeta$ and with the same half-open endpoint convention throughout.

Divide a block of length $m$ into complete $q$-blocks and a remainder of length less than $q$. The total counting error is at most $7$ per complete block plus at most $q-1$ in the remainder, giving the normalized bound
$$
\left|\frac1m\#\{0\le j<m:\{z+j\omega\}\in J\}-|J|\right|
\le\frac7q+\frac qm.
$$
Let $m\to\infty$ and then take $q\to\infty$. This proves the lemma for every initial phase, without Fourier estimates or assumptions on continued-fraction partial quotients.

### 3. Colour differences along an arbitrary dyadic ray

Write $x=2^ny$ with $1\le y<2$, and set
$$
\theta=\log_32,\qquad \omega=\frac{1+\theta}{3},\qquad z=\frac{\log_3y}{3}.
$$
If $\theta=a/b$ were rational with positive integers $a,b$, then $2^b=3^a$, contradicting unique prime factorization. Thus $\theta$, and hence $\omega$, is irrational.

For $i\in\{0,1,2\}$, define
$$
K_i(n,z)=\#\{0\le j\le n:\{z+j\omega\}\in[i/3,(i+1)/3)\},
$$
and
$$
c_i(n)=\#\{0\le j\le n:j\equiv i\pmod3\}.
$$
Both counts range over the same $n+1$ indices $j=0,\ldots,n$.

In column $u=n-j$, the largest admissible $v$ is
$$
H_j=\lfloor j\theta+\log_3y\rfloor,
$$
including equality when $2^{n-j}3^{H_j}=x$. The contribution of this column to $N_{r+1}-N_r$ telescopes as
$$
\begin{aligned}
\sum_{v=0}^{H_j}
\left(\mathbf1_{\{v\equiv n-j-r-1\}}-\mathbf1_{\{v\equiv n-j-r\}}\right)
&=\mathbf1_{\{H_j+j\equiv n-r+2\}}-\mathbf1_{\{j\equiv n-r\}},
\end{aligned}
$$
with congruences modulo $3$. Equivalently, the summand is $g(v)-g(v-1)$ for $g(v)=\mathbf1_{\{v\equiv n-j-r-1\}}$.

On the other hand,
$$
z+j\omega=\frac{j+j\theta+\log_3y}{3},
$$
and therefore
$$
\boxed{\lfloor3\{z+j\omega\}\rfloor\equiv H_j+j\pmod3.}\tag{2}
$$
This remains valid when $z+j\omega$ lies exactly on a thirds boundary: the floor and the left-closed, right-open interval assign that point to the interval on its right. Summing the column identity over $j$ yields
$$
\boxed{N_{r+1}(2^ny)-N_r(2^ny)=K_{n-r+2}(n,z)-c_{n-r}(n).}\tag{3}
$$

The rotation lemma applied to the $n+1$ indices gives
$$
K_i(n,z)=\frac{n+1}{3}+o(n),
$$
whereas direct counting in residue classes gives
$$
c_i(n)=\frac{n+1}{3}+O(1).
$$
Thus every colour difference of $N(2^ny)$ is $o(n)$. Subtracting $\delta$ changes any coordinate by at most one, so the same holds for $M$. Since
$$
|d|\le\max_rM_r-\min_rM_r,
$$
we obtain
$$
d(2^ny)=o(n).
$$
Now fix an arbitrary real $t\ge1$ and write $t=2^ky$ with $1\le y<2$. Replacing $n$ by $n+k$ in the preceding estimate gives
$$
d(2^nt)=d(2^{n+k}y)=o(n).
$$
The fixed initial phase $z$ may be any real phase; no sample-ray or almost-everywhere restriction is involved.

### 4. Frequency of ones

Summing (1) along $x=2^jt$ for $j=1,\ldots,n$ gives the exact telescope
$$
\boxed{\sum_{j=1}^na_j(t)=\frac13\sum_{j=1}^nh(2^jt)+d(2^nt)-d(t).}\tag{4}
$$
Moreover,
$$
h(2^jt)=(1+\lfloor j\theta+\log_3t\rfloor)\bmod3.
$$
With initial phase $\log_3t/3$ and rotation step $\theta/3$, the relation used in (2) shows that the three values of $h$ correspond to visits to the three intervals $[i/3,(i+1)/3)$. The step $\theta/3$ is irrational, so each value has frequency $1/3$. Hence the mean of $h(2^jt)$ tends to $(0+1+2)/3=1$. Dividing (4) by $n$ and using $d(2^nt)=o(n)$ proves that the frequency of ones is $1/3$.

### 5. The word is not eventually periodic

Suppose the word were eventually periodic with period $p>0$. Its positive frequency implies that some residue class modulo $p$ consists entirely of ones from some point onward. Along that residue class, the phase is again an irrational rotation, now with step $p\theta/3$.

By the rotation lemma, this suborbit enters $[2/3,1)$ infinitely often. At such an index $j$,
$$
\lfloor j\theta+\log_3t\rfloor\equiv2\pmod3,
$$
so $h(2^jt)=0$ and therefore $a_j(t)=\varepsilon(2^jt)=0$. This contradicts the eventual all-one residue class. The word is consequently not eventually periodic. Both digits occur infinitely often: ones have frequency $1/3$, and visits of the full orbit to the $h=0$ phase give infinitely many zeros.

### 6. Irrationality of the binary value

Suppose $U(t)$ were rational, and define its binary tails by
$$
r_n=2^nU(t)-\sum_{j=1}^na_j(t)2^{n-j}
=\sum_{k\ge1}a_{n+k}(t)2^{-k}.
$$
Because every tail word contains both zeros and ones infinitely often, $0<r_n<1$. Thus $r_n=\{2^nU(t)\}$ and
$$
r_{n+1}=\{2r_n\},\qquad a_{n+1}(t)=\lfloor2r_n\rfloor.
$$
If $U(t)$ is rational, the numbers $\{2^nU(t)\}$ take only finitely many values. The doubling recurrence then makes them eventually periodic, which would make $a_j(t)$ eventually periodic, contrary to Step 5.

The strict bounds $0<r_n<1$ also exclude the two alternative binary representations associated with eventually all-zero or all-one tails. Therefore $U(t)$ is irrational. $\square$

## Connection to Erdős #168

Let $\lambda$ denote the extremal density in [Erdős Problem 168](https://www.erdosproblems.com/168), and define
$$
B=\int_1^\infty\varepsilon(x)x^{-2}\,dx.
$$
The observable is bounded and measurable, with only finitely many jumps on bounded scale intervals. The partial sums for $U(t)$ converge uniformly on $1\le t<2$, with tail at most $2^{-J}$ after $J$ terms.

Splitting at dyadic scales and substituting $x=2^jt$, so that $x^{-2}dx=2^{-j}t^{-2}dt$, gives
$$
\begin{aligned}
B
&=\sum_{j\ge0}\int_{2^j}^{2^{j+1}}\varepsilon(x)x^{-2}\,dx\\
&=\sum_{j\ge1}\int_1^2 2^{-j}\varepsilon(2^jt)t^{-2}\,dt\\
&=\int_1^2\sum_{j\ge1}a_j(t)2^{-j}\,t^{-2}dt\\
&=\boxed{\int_1^2U(t)t^{-2}\,dt.}\tag{5}
\end{aligned}
$$
The $j=0$ shell vanishes because $\varepsilon=0$ on $[1,2)$; individual endpoints do not affect the integral. Non-negative summation permits the interchange of sum and integral. Equation (5) is only a change-of-variables identity.

The corrected colour count is motivated by the exact finite-cover theorem of Li, Li, and Yang. That external theorem is relevant to the original extremal-density problem, but it is not used in the ray theorem or in (5), and this note does not supply a new proof of it.

No irrationality of $B$ or $\lambda$ follows from the theorem. More generally, pointwise irrationality of an integrable function does not imply irrationality of its weighted integral.

## References

1. [Erdős Problems #168](https://www.erdosproblems.com/168), statement of the extremal-density and irrationality questions.
2. Jianbo Li, Shisheng Li, and Xicheng Yang, [*An exact formula for the density of sets without $\{n,2n,3n\}$*](https://arxiv.org/abs/2612.11149), arXiv:2612.11149. This provides background for the corrected colour count and the original density problem; it is not a dependency of the ray theorem or of (5).
3. The uniform frequency fact for irrational rotations and the eventual-periodicity fact for rational binary expansions are proved in Steps 2 and 6 above.

## Acknowledgments

AI tools assisted with manuscript preparation and internal checks.
