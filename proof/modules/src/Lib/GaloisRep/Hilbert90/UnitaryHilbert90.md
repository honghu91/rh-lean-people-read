# 同余层上的酉群 Hilbert 90

设 $O$ 是带对合的交换 profinite 环。环自同态 $\tau$ 与对合交换，满足层 $0$ 的温和性条件，特别是 $\tau^p=1$ 且存在 $\tau$ 迹等于 $1$ 的元素。还假设有 $\tau$ 固定的 $c\in O$，使 $c-c^*$ 可逆。证明先在矩阵的特征多项式商环中构造一个校正元，再用它把一般线性群的 Hilbert 90 解修正为酉矩阵。 [同余层上的一般线性群 Hilbert 90](/proof/notes?file=src%2FLib%2FGaloisRep%2FHilbert90%2FTameDescent.lean#l120-istameatlevelhilbert90_gl)

### L28 exists_twisted_root

设 $m=m^*=\tau(m)$，$Q$ 是 $Y$ 的特征多项式，且其系数变换在 $\tau$ 下给回 $Q$。给定 $k\in\{0,1\}$，假设 $I+mY$ 可逆，且 $Y^*(I+mY)^k=(-1)^kY$。我们要构造一组多项式，可以在任一带相容对合的 $O$ 代数中对满足 $Q(B)=0$ 的元素求值，给出所需校正。

在 $A=O[X]/(Q)$ 中记 $b=[X]$、$u=1+mb$。由 $I+mY$ 可逆及特征多项式求值的可逆性判据，$1+mX$ 与 $Q$ 互素，故 $u$ 可逆。令 $\theta$ 对系数施加 $\tau$ 并固定 $b$。令 $\sigma$ 对系数施加对合，并把 $b$ 送到 $(-1)^k b u^{-k}$。取代表 $u^{-1}$ 的多项式 $w$。由矩阵假设，$Y^*$ 等于 $\bigl(X(-w)^k\bigr)(Y)$，而其特征多项式由对 $Q$ 的系数施加对合得到。特征多项式的复合整除公式使这个新多项式在 $(-1)^k b u^{-k}$ 处为零，故 $\sigma$ 在商环上有定义。$k=0$ 时 $\sigma$ 固定 $b$。$k=1$ 时 $\sigma(b)=-b/u$ 且 $\sigma(u)=u^{-1}$。两种情形都给出 $\sigma^2=1$。因 $\tau$ 与系数对合交换且 $\tau$ 固定 $m$，$\theta$ 与 $\sigma$ 交换。 [多项式求值的可逆性判据](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FValuedMatrix.lean#l37-isunit_aeval_iff_iscoprime) · [特征多项式的复合整除](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FValuedMatrix.lean#l31-charpoly_dvd_charpoly_aeval_comp) · [Lean 源码 · 在特征多项式商环上构造两个相容的自同态](/?file=src%2FLib%2FGaloisRep%2FHilbert90%2FUnitaryHilbert90.lean&view=source&end=49#L35)

令 $S=A^\theta$，记 $n_k=mb^{1-k}\in S$。$Q$ 首一，所以 $A$ 的加法群同构于 $O$ 的有限次幂，因而满足 profinite 条件。$\theta$ 的迭代周期与层 $0$ 的迹一元素从 $\tau$ 沿系数映射传到 $A$。由迹一元素可构造到固定子环的加性投影，故 $S$ 也满足 profinite 条件。$\sigma$ 保持 $S$ 和 $n_k$，而 $c-c^*$ 在 $S$ 中仍为单位。因此 $\sigma$ 满足模数 $n_k$ 的二次温和条件。按 $k$ 的取值构造 $T\in S^\times$。 [固定子环的 profinite 性质](/proof/notes?file=src%2FLib%2FGaloisRep%2FHilbert90%2FTameDescent.lean#l68-isprofiniteringeqlocus) · [可逆差给出二次温和性](/proof/notes?file=src%2FLib%2FGaloisRep%2FHilbert90%2FTameDescent.lean#l39-istameatlevelof_skew)

- 若 $k=0$，则 $u=1+n_0$ 被 $\sigma$ 固定，且 $u^{-1}\equiv1\bmod n_0$。用该层的单位范数满射，取得 $T\equiv1\bmod n_0$，使 $T\sigma(T)=u^{-1}$。
- 若 $k=1$，则 $u\sigma(u)=1$，且 $u\equiv1\bmod n_1$。用单位 Hilbert 90，取得 $T\equiv1\bmod n_1$，使 $u\sigma(T)=T$。

于是 $T=1+mb^{1-k}y$，其中 $y\in S$，并且

$$
T^{1-k}u\,\sigma(T)=T^k .
$$

将 $y$ 写成多项式代表时，它在商环中的类仍被 $\theta$ 固定。 [Lean 源码 · 在固定子环分别应用范数满射与 Hilbert 90](/?file=src%2FLib%2FGaloisRep%2FHilbert90%2FUnitaryHilbert90.lean&view=source&end=65#L50) · [单位 Hilbert 90](/proof/notes?file=src%2FLib%2FGaloisRep%2FHilbert90%2FTameDescent.lean#l161-istameatlevelhilbert90_unit) · [单位范数满射](/proof/notes?file=src%2FLib%2FGaloisRep%2FHilbert90%2FTameDescent.lean#l170-istameatlevelexists_norm)

若 $\tau$ 还在层 $m$ 温和，向 $A$ 传递该性质后，可对 $\theta$ 固定且模 $m$ 同余于 $1$ 的 $T$ 使用范数满射。取一个单位 $1+mz$，其逆写成 $1+mz'$，使 $\prod_{i=0}^{p-1}\theta^i(1+mz)=T$。最后，任何 $Q(B)=0$ 都给出求值映射 $A\to O[B]$。它把固定关系、两个逆元的乘积和范数恒等式送到 $B$ 处。若 $B^*(1+mB)^k=(-1)^kB$，它还把 $\sigma$ 送成对合，因为两者在系数和生成元上相容，于是得到 $T^{1-k}(1+mB)T^*=T^k$。 [Lean 源码 · 第二次取范数原像并沿求值映射传递各等式](/?file=src%2FLib%2FGaloisRep%2FHilbert90%2FUnitaryHilbert90.lean&view=source&end=74#L66)

[Lean 源码](/?file=src%2FLib%2FGaloisRep%2FHilbert90%2FUnitaryHilbert90.lean&view=source&end=74#L28)

### L79 exists_fixed_orthonormal_frame

设 $Y$ 可逆、厄米并被 $\tau$ 固定。取 $B=Y-I$，对它的特征多项式使用 L28，参数选 $m=1$、$k=0$。Cayley–Hamilton 保证 $B$ 可在该商环上求值，$B=B^*$ 且 $I+B=Y$ 可逆。得到 $T=I+B y(B)$，满足 $\tau(T)=T$ 和 $TYT^*=I$。取 $g=T^*$、$W=y(B)^*$，便有

$$
g=I+W(Y-I),\qquad \tau(g)=g,\qquad g^*Yg=I .
$$

差值 $g-I=W(Y-I)$，因此 $Y$ 与恒等矩阵的同余也传给 $g$。 [Lean 源码 · 对 $Y-I$ 应用 $k=0$ 的构造](/?file=src%2FLib%2FGaloisRep%2FHilbert90%2FUnitaryHilbert90.lean&view=source&end=83#L76)

### L88 unitary_hilbert90_at_level

设模数 $m$ 自伴，$\tau$ 在层 $m$ 温和，$s$ 酉且 $s\equiv I\bmod m$，并满足 $s\,\tau(s)\cdots\tau^{p-1}(s)=I$。一般线性群的 Hilbert 90 先给出可逆 $a\equiv I\bmod m$，满足 $s\,\tau(a)=a$。令 $C=a^*a$。从 $s^*s=I$ 和 $\tau$ 与对合交换得

$$
\tau(C)=\tau(a)^*\tau(a)
=(s\,\tau(a))^*(s\,\tau(a))=a^*a=C.
$$

$C$ 可逆且厄米，并且 $C-I$ 的每项属于 $mO$。L79 给出固定校正元 $b=I+W(C-I)$，使 $b^*Cb=I$，因此 $b\equiv I\bmod m$。取 $g=ab$。它满足 $g^*g=I$ 且 $g\equiv I\bmod m$。最后

$$
s\,\tau(g)=s\,\tau(a)\tau(b)=ab=g .
$$

这给出同一同余层内的酉解 $s=g\,\tau(g)^{-1}$。 [Lean 源码 · 从一般线性群解提取固定的 Gram 矩阵并作酉校正](/?file=src%2FLib%2FGaloisRep%2FHilbert90%2FUnitaryHilbert90.lean&view=source&end=96#L85)
