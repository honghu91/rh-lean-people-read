# 标量作用上的 Möbius 与 Green 函数

### L17 card_GL_eq_prod

在 $k^n$ 中依次选有序基。已经选定 $i$ 个独立向量时，其张成空间有 $q^i$ 个向量，下一项有 $q^n-q^i$ 种选法。故群阶为 $\prod_{i=0}^{n-1}(q^n-q^i)$。提出每项的 $q^i$ 后，另一因子的指数 $n-i$ 枚举 $1,\ldots,n$，因此也可写成 $\prod_{i=0}^{n-1}q^i(q^{i+1}-1)$。自然数等式映到任意目标域仍成立。[Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalAtScalars.lean&view=source&end=21#L15)

### L28 moebius_and_greenCuspidal_lsmul

设 $F=k[z]$ 为有 $Q$ 个元素的域，$V$ 是 $m$ 维 $F$ 空间，$g$ 为 $z$ 在 $V$ 上的乘法。一个 $k$ 子空间在 $g$ 下稳定，当且仅当它在 $F$ 下是子空间，因为 $F$ 中各标量都是 $z$ 的多项式。考虑多项式

$$
M(X)=\sum_{W\le_F V}\mu(g_{V/W})X^{\dim_F W}.
$$

它首一且次数为 $m$，因为只有 $W=V$ 贡献最高次项，且零维的 $\mu$ 为 $1$。对 $0\le i<m$，$(Q^i)^{\dim W}$ 是 $W$ 中有序 $i$ 元组的数目。把 $M(Q^i)$ 展开后，先固定 $V$ 中一个元组，再对包含该元组的 $W$ 求和。若其张成 $U$，这部分和就是 $\sum_{W\supseteq U}\mu(g_{V/W})=(\mathbf1*\mu)(g_{V/U})$。由于 $\dim U\le i<m$，商为正维，Hall 单位元的该值为零。故 $M$ 的 $m$ 个不同根为 $1,Q,\ldots,Q^{m-1}$，从而 $M(X)=N(X)=\prod_{i=0}^{m-1}(X-Q^i)$。[Lean 源码 · 多项式插值与元组计数](/?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalAtScalars.lean&view=source&end=53#L32)

常数项对应 $W=0$，因此 $\mu(g)=N(0)$。令 $P$ 为 $z$ 的最小多项式，$S$ 为 $\eta$ 在 $P$ 的各根上的值之和。$g|_W$ 的特征多项式是 $P^{\dim_F W}$，其 Brauer 根和为 $(\dim_F W)S$。代入 $C_\eta=-B_\eta*\mu$，得到 $C_\eta(g)=-S M'(1)=-S N'(1)$。[Green 函数与 Hall 逆](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalFunction.lean#l98-hallgreencuspidal_mul_constone) · [Lean 源码 · 读出常数项和导数](/?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalAtScalars.lean&view=source&end=43#L35)

[Lean 源码](/?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalAtScalars.lean&view=source&end=53#L28)

### L55 mulMu_greenCuspidal_lsmul

设 $m>0$。由 L28，

$$
N(0)=(-1)^mQ^{m(m-1)/2},\qquad
N'(1)=(-1)^{m-1}\prod_{i=1}^{m-1}(Q^i-1).
$$

乘起来并计入 $C_\eta(g)=-S N'(1)$ 的负号，得到 $C_\eta(g)\mu(g)(Q^m-1)=S|\mathrm{GL}_m(F)|$。最后，一个 $k$ 线性自同构与乘以 $z$ 交换，当且仅当它与 $F=k[z]$ 的所有标量作用交换，也就是 $F$ 线性的。因此 $\mathrm{GL}_m(F)$ 的阶恰是 $g$ 在 $k$ 线性一般线性群中的中央化子阶。$Q^m-1=|V|-1$ 即原式的乘因子。[Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalAtScalars.lean&view=source&end=63#L55)
