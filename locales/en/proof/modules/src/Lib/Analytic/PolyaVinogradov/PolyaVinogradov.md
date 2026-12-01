# Gauss sums and the Pólya–Vinogradov inequality

Fix a positive integer $q$. A Dirichlet character modulo $q$ takes values in zero and the roots of unity, which have absolute value $1$. Write $e_q(x)=e^{2\pi ix/q}$.

## From primitive characters to general characters

### L21 norm_gaussSum_of_isPrimitive

**Proposition.** If $\chi$ is primitive modulo $q$, then $\tau(\chi)=\sum_{a\bmod q}\chi(a)e_q(a)$ satisfies $|\tau(\chi)|=\sqrt q$.

**Proof.** Write $G(k)=\sum_a\chi(a)e_q(ka)$. The finite Fourier transform of the primitive character is $G(k)=\overline{\chi(k)}\tau(\chi)$. For a unit $k$, this follows by replacing $a$ by $k^{-1}a$. For a nonunit $k$, put $q'=q/(q,k)$. The additive factor depends only on $a\bmod q'$. If $q'<q$, primitivity gives a unit modulo $q$ with $u\equiv1\pmod{q'}$ and $\chi(u)\ne1$. Indeed, reduction from the unit group modulo $q$ to that modulo $q'$ is surjective. If $\chi$ were identically $1$ on the kernel, it would be induced by a character modulo $q'$. Replacing $a$ by $ua$ leaves the additive factor fixed and multiplies the character weight by $\chi(u)$, so $G(k)=0$.

By orthogonality of additive characters,

$$
|\tau(\chi)|^2\sum_{k\bmod q}|\chi(k)|^2
=\sum_{k\bmod q}|G(k)|^2
=q\sum_{a\bmod q}|\chi(a)|^2.
$$

Cancel the nonzero factor $\sum_a|\chi(a)|^2=\varphi(q)$ on the two sides. The Lean proof obtains the same absolute value through the double discrete Fourier transform identity. [Lean source · Fourier transform of a primitive character and the norm of its Gauss sum](/?file=src%2FLib%2FAnalytic%2FPolyaVinogradov%2FPolyaVinogradov.lean&view=source&end=24#L20)

### L30 polya_vinogradov

**Proposition.** For every nonprincipal character $\chi\bmod q$ and integer $X\ge0$,

$$
\left|\sum_{1\le n\le X}\chi(n)\right|\le 2\sqrt q(1+\log q).
$$

**Bound for a primitive character.** Let $\psi$ be a primitive nonprincipal character modulo $M$. Apply Fourier inversion and the Gauss sum formula to expand $\psi(n)$. The zero-frequency coefficient vanishes because $\sum_{a\bmod M}\psi(a)=0$. After division by $M$, the other coefficients have absolute value at most $1/\sqrt M$. For $1\le k<M$, the finite geometric sum gives

$$
\left|\sum_{1\le n\le Y} e_M(-kn)\right|
\le\frac{2}{|1-e_M(-k)|}=\frac{1}{\sin(\pi k/M)}.
$$

Let $x=k/M$. Concavity of sine on $[0,\pi]$ gives $\sin(\pi x)\ge2\min(x,1-x)\ge2x(1-x)$. Thus the geometric sum is bounded by $\tfrac{M}{2}(1/k+1/(M-k))$. Sum over the frequencies and use the harmonic sum bound to obtain

$$
\left|\sum_{1\le n\le Y}\psi(n)\right|
\le\sqrt M\sum_{k=1}^{M-1}\frac1k
\le\sqrt M(1+\log M).
$$

[Lean source · Remove the zero frequency and bound the geometric and harmonic sums](/?file=src%2FLib%2FAnalytic%2FPolyaVinogradov%2FPolyaVinogradov.lean&view=source&end=63#L44)

**General nonprincipal characters.** Take the primitive character $\psi\bmod M$ inducing $\chi$ and write $q=Mr$. Since $\chi$ is nonprincipal, so is $\psi$. The change of modulus gives $\chi(n)=\psi(n)\mathbf1_{(n,r)=1}$. Use the Möbius identity $\mathbf1_{(n,r)=1}=\sum_{d\mid(n,r)}\mu(d)$ and set $n=dm$ to obtain

$$
\sum_{1\le n\le X}\chi(n)=
\sum_{d\mid r}\mu(d)\psi(d)\sum_{1\le m\le\lfloor X/d\rfloor}\psi(m).
$$

Since $|\mu(d)\psi(d)|\le1$, each summand has absolute value at most $\sqrt M(1+\log M)$. Pair the divisors by $d\leftrightarrow r/d$. At least one divisor in each pair is at most $\sqrt r$, so there are at most $2\sqrt r$ divisors. Now use $\sqrt r\sqrt M=\sqrt q$ and $M\le q$. [Lean source · Expand the inducing primitive character and count divisors](/?file=src%2FLib%2FAnalytic%2FPolyaVinogradov%2FPolyaVinogradov.lean&view=source&end=43#L30)

[Lean source](/?file=src%2FLib%2FAnalytic%2FPolyaVinogradov%2FPolyaVinogradov.lean&view=source&end=63#L30)
