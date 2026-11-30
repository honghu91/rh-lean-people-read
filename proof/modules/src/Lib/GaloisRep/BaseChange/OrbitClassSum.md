# 同余水平的匹配根与双陪集计数

### L25 IsRootQuotient

IsRootQuotient 将 $z$ 在矩阵 $\gamma$ 处求值，记为 $Z$，并要求 $aZ^*=Z$，其中 $*$ 是矩阵的共轭转置。若 $Z$ 可逆，右乘 $(Z^*)^{-1}$ 得 $a=Z(Z^*)^{-1}$。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FOrbitClassSum.lean&view=source#L25)

### L30 IsNormRoot

IsNormRoot 要求 $z$ 的 $(1-u)$ 部分与常数多项式一的相同。对每个特征多项式为 $P$ 的酉矩阵 $\gamma$，还要求任意大小、被 $P$ 消去的矩阵 $A$ 有 $\det z(A)$ 来自单位子群 $D$。最后令 $Z$ 为 $z$ 关于 $\sigma$ 的长度 $q$ 扭曲范数在 $\gamma$ 的值，要求 $(1+u(\gamma-1))Z^*=Z$。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FOrbitClassSum.lean&view=source&end=32#L30)

### L39 IsMatchingPair

IsMatchingPair 首先要求 $\varphi(k^{-1}\delta\,\sigma(k))=\varphi(\delta)$ 对所有 $k\in K$ 成立。其余只检验在 $j(\operatorname{supp}f)$ 或 $\mathrm{Nm}_\sigma(\operatorname{supp}\varphi)$ 中出现的 $\sigma$ 固定特征多项式 $P$。对每个这样的 $P$ 选一个满足 IsNormRoot 的 $z$。对任意特征多项式为 $P$ 的 $\gamma$ 及满足根商关系的 $a$，若 $j(g)=\gamma=\mathrm{Nm}_\sigma(a)$，要求 $f(g)=\varphi(a)$。并且若 $\mathrm{Nm}_\sigma(\delta)=\gamma$、$\varphi(\delta)\ne0$，要求 $\delta\in aK$。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FOrbitClassSum.lean&view=source&end=43#L39)

### L46 CocyclesSplit

CocyclesSplit 对 $K$ 内每个扭曲范数为一的 $s$，要求存在 $t\in K$。$t$ 的 $(1-u)$ 部分为一的对应部分，且扭曲变换 $t^{-1}s\tau(t)$ 的 $u$ 部分为一的对应部分。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FOrbitClassSum.lean&view=source&end=47#L46)

### L58 isMatchingPair_congruence_level

记 $\iota:O\to R$ 为结构映射，在 $R$ 内省略此嵌入。由 $mv=u,\ uv=v,\ m=uM$ 得 $u^2=u$ 及 $um=m$。这三个关系唯一确定 $u,v$。由于 $m$ 被共轭和 $\sigma$ 固定，$u,v$ 也被二者固定。对 $g\in L$，取 $Y_g$ 使 $\iota Y_g=v(g-1)$，则 $1+mY_g$ 的像是 $1+u(g-1)$。由 mem_range_map 及 $\iota$ 单射，这个矩阵是定义在 $O$ 上的酉矩阵，提升了 $g$ 的 $u$ 部分。

若 $s\in L$ 的扭曲范数为一，取其上述提升。切到 $u$ 部分与扭转交换，而 $\sigma$ 延拓 $\tau$，故提升的范数也是一。用 unitary_hilbert90_at_level 得 $t=1+mW$，使提升的 $s$ 与 $\tau(t)$ 的乘积为 $t$。其在 $R$ 的像属于 $L$，因为 $v(t-1)$ 由 $uW$ 提升。$um=m$ 使它在 $(1-u)$ 部分为一。将 Hilbert 90 等式映到 $R$ 并取 $u$ 部分，得到所需的 $u(t^{-1}s\sigma(t))=u$。

对指标函数，$K=L$ 内的扭曲共轭每次左右乘的都是 $L$ 的元素，因此保持是否属于 $L$。对匹配所需的 $P$，可取 $g$ 使其特征多项式为 $P$，且 $g$ 来自 $j(\operatorname{supp}(1_L\circ j))$ 或来自 $\mathrm{Nm}_\sigma(\operatorname{supp}1_L)$。第一种直接给出 $g\in L$，第二种由 $\sigma$ 稳定和乘法封闭也给出 $g\in L$。令 $Q(r)(X)=r(v(X-1))$，系数经 $\iota$。因为 $Q(r)(g)=\iota(r(Y_g))$，charpoly_dvd_charpoly_aeval_comp 说明对任意被 $P$ 消去的矩阵 $A$，$Q(r)(A)$ 被 $r(Y_g)$ 的特征多项式消去。用 $P$ 对 $\sigma$ 不变、酉关系给出的 $Y_g^*(1+mY_g)=-Y_g$，以及 $1+mY_g$ 可逆，应用 exists_twisted_root 在次数参数 $1$ 的情形。得到 $z,z'$，在每个这样的 $A$ 的坐标 $v(A-1)$ 处，$1+mz'$ 与 $1+mz$ 互逆，其扭曲范数也满足引理中的根关系。取所求多项式为 $Q(1+mz)$。

由 $(1-u)m=0$，此多项式在 $(1-u)$ 部分为一。为检验行列式，将前段的消去关系用于 $r=-z,-z'$。相应特征多项式由于整除来自 $O$ 的首一多项式的幂而系数整，由 $O$ 在 $R$ 中整闭，系数来自 $O$。其反转多项式在 $m$ 与零的值之差被 $m$ 整除，分别给出 $\det(1+mz)$ 及其逆各为 $1$ 加上 $M$ 的倍数，因 $M\mid m$。两者互逆，故由题设属于 $D$。对酉矩阵 $\gamma$，Cayley–Hamilton 使 $P(\gamma)=0$，且 $X_\gamma=v(\gamma-1)$ 满足 $X_\gamma^*(1+mX_\gamma)=-X_\gamma$。$Q$ 与扭曲范数交换，因为 $v$ 被 $\sigma$ 固定且 $\iota$ 与两个作用相容。由 exists_twisted_root 的关系得所需范数根商等式。

最后，若 $\gamma\in L$ 且 $a$ 满足所给根商关系，取 $Y_\gamma$ 及 $Z=(1+mz)(Y_\gamma)$、$Z'=(1+mz')(Y_\gamma)$，有 $Z'Z=1$。在根商等式右乘 $(Z')^*$ 并取 $v$ 倍，可将 $v(a-1)$ 写作 $u(z(Y_\gamma)+Zz'(Y_\gamma)^*)$ 的像，因此 $a\in L$。由稳定性，$a\in L$ 又推出其范数属于 $L$。故当 $j(g)=\mathrm{Nm}_\sigma(a)=\gamma$ 时，两指标值相同。若 $\delta$ 的范数为 $\gamma$ 且其指标非零，则 $\delta\in L$，其范数和 $a$ 也属于 $L$，所以 $a^{-1}\delta\in L$。这完成匹配的两项条件。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FOrbitClassSum.lean&view=source&end=109#L58)

### L113 exists_isUnit_sub_star

CM 共轭不同于恒等（complexConj_ne_one），故存在 $z$ 不被共轭固定。数域中每个非零元可逆，因而 $z-\bar z$ 是单位。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FOrbitClassSum.lean&view=source&end=114#L113)

### L123 classSum_card_orbit

固定 $g\in G$。对双陪集代表 $d\in\Delta\backslash H/L$，令 $T(g,\iota(d))=\{\gamma\in\Gamma:g^{-1}\gamma\iota(d)\in K\}$，由 exists_transporter 它有限。将其中每个 $\gamma$ 在点 $\gamma e$ 记一次权 $1/|\operatorname{Aut}_L(d)|$。所得有限和恰是 $S(g)$ 的指标函数。确实，任何被记的点在 $\Gamma e$ 中，且由 $\iota(d)e=e$ 也在 $gKe$ 中。反过来，若 $y=ae=gke$，$a\in\Gamma,k\in K$，则 $a^{-1}gk$ 固定 $e$，可写作 $\iota(h)$。在点 $y$ 计数的 $\gamma$ 唯一写作 $a\iota(b)$。其传送条件等价于 $b\in\Delta$ 且 $h^{-1}bd\in L$。这只在 $d$ 与 $h$ 同一双陪集时有解，并且解数为该双陪集的自同构群阶。乘相应倒数权重后等于一。

对所有点求和，得 $f(g)=\sum_d |T(g,\iota(d))|/|\operatorname{Aut}_L(d)|$。再对 $\Gamma\backslash G/K$ 作加权求和并交换两个有限和。对固定 $d$，只有 $g$ 与 $\iota(d)$ 同一个双陪集时传送者非空，此时计数为 $\operatorname{Aut}_K(g)$ 的阶，消去外层倒数权。留下 $\sum_d 1/|\operatorname{Aut}_L(d)|$，正是 $\mathrm{classSum}(\Delta,L,1)$。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FOrbitClassSum.lean&view=source&end=140#L123)
