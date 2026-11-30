# Gauss 和与 Pólya–Vinogradov 不等式

固定正整数 $q$。模 $q$ 的 Dirichlet 特征标取值为零，或为模长 $1$ 的单位根。记 $e_q(x)=e^{2\pi ix/q}$。

## 从本原特征标到一般特征标

### L21 norm_gaussSum_of_isPrimitive

**命题。** 如果 $\chi$ 是模 $q$ 的本原特征标，那么 $\tau(\chi)=\sum_{a\bmod q}\chi(a)e_q(a)$ 满足 $|\tau(\chi)|=\sqrt q$。

**证明。** 设 $G(k)=\sum_a\chi(a)e_q(ka)$。本原特征标的有限 Fourier 变换公式给出 $G(k)=\overline{\chi(k)}\tau(\chi)$。在单位 $k$ 上，这是把 $a$ 换成 $k^{-1}a$。在非单位 $k$ 上，令 $q'=q/(q,k)$，加性因子只依赖 $a\bmod q'$。若 $q'<q$，由本原性可取 $u\equiv1\pmod{q'}$ 的模 $q$ 单位且 $\chi(u)\ne1$，因为模 $q$ 的单位群到模 $q'$ 的单位群满射；若 $\chi$ 在核上恒为 $1$，它便由模 $q'$ 的特征标诱导。将 $a$ 换成 $ua$ 后，加性因子不变而权重乘以 $\chi(u)$，故 $G(k)=0$。

由加性特征标的正交关系，

$$
|\tau(\chi)|^2\sum_{k\bmod q}|\chi(k)|^2
=\sum_{k\bmod q}|G(k)|^2
=q\sum_{a\bmod q}|\chi(a)|^2.
$$

两端消去非零的 $\sum_a|\chi(a)|^2=\varphi(q)$。Lean 用两次离散 Fourier 变换的反演恒等式取得相同的模长。 [Lean 源码 · 本原特征标的傅里叶变换与 Gauss 和范数](/?file=src%2FLib%2FAnalytic%2FPolyaVinogradov%2FPolyaVinogradov.lean&view=source&end=24#L20)

### L30 polya_vinogradov

**命题。** 对任意非主特征标 $\chi\bmod q$ 和整数 $X\ge0$，

$$
\left|\sum_{1\le n\le X}\chi(n)\right|\le 2\sqrt q(1+\log q).
$$

**本原特征标的估计。** 设 $\psi$ 是模 $M$ 的本原非主特征标。用上面的 Gauss 和公式和 Fourier 反演展开 $\psi(n)$。零频系数为零，因为 $\sum_{a\bmod M}\psi(a)=0$。其余频率的系数除以 $M$ 后，模长至多为 $1/\sqrt M$。对于 $1\le k<M$，有限等比和给出

$$
\left|\sum_{1\le n\le Y} e_M(-kn)\right|
\le\frac{2}{|1-e_M(-k)|}=\frac{1}{\sin(\pi k/M)}.
$$

令 $x=k/M$。正弦函数在 $[0,\pi]$ 的凹性给出 $\sin(\pi x)\ge2\min(x,1-x)\ge2x(1-x)$。所以该等比和至多为 $\tfrac{M}{2}(1/k+1/(M-k))$。求和并用调和和上界，得到

$$
\left|\sum_{1\le n\le Y}\psi(n)\right|
\le\sqrt M\sum_{k=1}^{M-1}\frac1k
\le\sqrt M(1+\log M).
$$

[Lean 源码 · 消去零频、控制几何和与调和和](/?file=src%2FLib%2FAnalytic%2FPolyaVinogradov%2FPolyaVinogradov.lean&view=source&end=63#L44)

**去掉本原性假设。** 取诱导 $\chi$ 的本原特征标 $\psi\bmod M$，写 $q=Mr$。由于 $\chi$ 非主，$\psi$ 也非主。提升模数意味着 $\chi(n)=\psi(n)\mathbf1_{(n,r)=1}$。用 Möbius 恒等式 $\mathbf1_{(n,r)=1}=\sum_{d\mid(n,r)}\mu(d)$ 并令 $n=dm$，得到

$$
\sum_{1\le n\le X}\chi(n)=
\sum_{d\mid r}\mu(d)\psi(d)\sum_{1\le m\le\lfloor X/d\rfloor}\psi(m).
$$

因 $|\mu(d)\psi(d)|\le1$，每项绝对值至多为 $\sqrt M(1+\log M)$。约数可按 $d\leftrightarrow r/d$ 配对，每对至少一个约数不超过 $\sqrt r$，故约数总数至多为 $2\sqrt r$。用 $\sqrt r\sqrt M=\sqrt q$ 和 $M\le q$ 即得。 [Lean 源码 · 用本原特征标的展开与约数计数](/?file=src%2FLib%2FAnalytic%2FPolyaVinogradov%2FPolyaVinogradov.lean&view=source&end=43#L30)

[Lean 源码](/?file=src%2FLib%2FAnalytic%2FPolyaVinogradov%2FPolyaVinogradov.lean&view=source&end=63#L30)
