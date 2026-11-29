# The sharp reverse Markov bound at Gauss nodes

We prove the sharp Gauss bound in [William W. Hager's prize problem](https://people.clas.ufl.edu/hager/files/prize.pdf). The general bound of 2, including the Radau case, follows from the argument of Hager, Liu, Mohapatra, Rao and Wang in [Proposition 9.1](https://people.clas.ufl.edu/hager/files/gaussconstraints-1.pdf).

Write the Gauss–Legendre nodes and weights as $x_1<\cdots<x_N=a$ and $w_1,\ldots,w_N$. Let $P(X)=\prod_j(X-x_j)$, $B_j(X)=P(X)/(X-x_j)$ and $L_j(X)=B_j(X)/B_j(x_j)$. All integrals without bounds below are over $[-1,1]$. Gaussian quadrature is exact through degree $2N-1$. In particular, $\int P r=0$ for $\deg r<N$, and $\int L_j^2=\int L_j=w_j>0$.

## Endpoint weights and spacing

Put $A(X)=1-X^2$. The integral of $(AB_j^2)'$ vanishes and quadrature is exact for this derivative. The only nonzero contribution can come from $x_j$. As $w_j>0$ and $B_j(x_j)\ne0$, this gives

$$
A(x_j)B'_j(x_j)=x_j B_j(x_j).
\qquad(1)
$$

At a node, $P'=B_j$ and $P''=2B'_j$, so $(AP')'$ vanishes at every node. Its degree is at most $N$, hence $(AP')'=cP$ for some real $c$. The derivative of $A(P')^2-cP^2$ is $2X(P')^2$. Therefore $E_j=A(x_j)P'(x_j)^2$ is nondecreasing among nonnegative nodes.

For $N\ge2$, the polynomial $B_i-B_j$ has degree at most $N-2$ because both factors are monic. Integration by parts and orthogonality give $\int A P'(B_i-B_j)=0$. Applying quadrature to this same integral gives $w_iE_i=w_jE_j$. The rule is symmetric about zero. This symmetry also follows from exactness alone. The reflected rule is exact by change of variables, and applying both rules to $P$ times a Lagrange basis polynomial for the reflected nodes shows that each reflected node is a root of $P$. Applying both rules to the square of an original basis polynomial then gives equality of the reflected weights. Thus $w_N\le w_i$ for every $i$. Since $L_N(t)\ge1$ for $a\le t\le1$,

$$
1-a\le \int_a^1 L_N(t)^2\,dt\le w_N\le w_i.
\qquad(2)
$$

For each $i<N$, the product formula for $B_N$ gives $B_N'(a)/B_N(a)\ge1/(a-x_i)$. Equation (1) therefore gives $1-a^2\le a(a-x_i)$. As $a<1$, we obtain $a-x_i\ge1-a^2$, and consequently $2(1+x_i)\le(1+a)^2$.

## The bounds

Suppose $p(-1)=0$, $\deg p\le N$ and $|p'(x_j)|\le1$ at all nodes. Exactness gives $\int (p')^2=\sum_j w_j p'(x_j)^2\le\sum_j w_j=2$. By Cauchy–Schwarz, $|p(t)|^2\le2(1+t)$ for $-1\le t\le1$. This proves the bound of 2 for either rule, since the argument only needs exactness through degree $2N-2$, which Gauss–Radau also has. At every Gauss node $x_i<a$, the spacing estimate gives the sharper bound $|p(x_i)|\le1+a$.

At the last Gauss node, (2) and Cauchy–Schwarz give

$$
\int_a^1L_i(t)\,dt\le\sqrt{(1-a)\int_a^1L_i(t)^2\,dt}\le w_i.
$$

It follows that every truncated weight $u_i=\int_{-1}^a L_i(t)\,dt$ is nonnegative. Interpolation of $p'$ now gives $|p(a)|\le\sum_i u_i|p'(x_i)|\le\sum_i u_i=1+a$. For $N=1$ the same bound follows directly because $p'$ is constant. The polynomial $p(t)=1+t$ attains the claimed constant at the last node.

## Lean verification

`HagerReverseMarkov.gauss_bound` proves the sharp Gauss bound and `HagerReverseMarkov.radau_bound` proves the general bound used for Radau. The Lean statements specify the quadrature rules by their degrees of exactness, $2N-1$ and $2N-2$, respectively.

```sh
lake exe cache get
lake build HagerReverseMarkov
```

Both theorems use only `propext`, `Classical.choice` and `Quot.sound`. The formalization and proof development used OpenAI Codex.
