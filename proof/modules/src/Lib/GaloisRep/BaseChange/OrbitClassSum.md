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

设 $O$ 是在 $R$ 中整闭的 profinite 环，$\iota:O\to R$ 是结构嵌入。设 $\sigma$ 延拓与共轭交换的 $\tau$，后者在 $0,m$ 两层满足温和条件，固定 $c$ 且 $c-\bar c$ 为单位。以下省略 $\iota$。由 $mv=u,\ uv=v,\ m=uM$ 得 $u^2=u$ 及 $um=m$。对任何满足这些关系的另一对 $(u',v')$，有 $uu'=umv'=mv'=u'$，对换两对得 $uu'=u$，继而 $v=uv=mv'v=uv'=v'$。因此 $u,v$ 唯一，并随 $m$ 被共轭和 $\sigma$ 固定。设 $L$ 是题设的 $\sigma$ 稳定子群。对 $g\in L$，取 $Y_g$ 使 $\iota Y_g=v(g-1)$。$1+mY_g$ 的像是 $1+u(g-1)$，即 $g$ 的 $u$ 部分配上补部的单位矩阵。因 $u$ 是自共轭幂等元，这个切取仍为酉矩阵，再由 $\iota$ 单射将酉性传回 $O$。

若 $s\in L$ 的扭曲范数为一，取其上述提升。切取 $u$ 部分是与扭转交换的群同态，且 $\sigma$ 延拓 $\tau$，所以由单射性提升的范数也是一。层级酉 Hilbert 90 给出 $t=1+mW$，使提升的 $s$ 左乘 $\tau(t)$ 等于 $t$。$t$ 在 $R$ 的像属于 $L$，因为 $v(t-1)$ 是 $uW$ 的像。$um=m$ 使补部为一。再将 Hilbert 90 等式映到 $R$ 并取 $u$ 部分，得 $u(t^{-1}s\sigma(t))=u$，证明所需的余循环分解。 [层级酉 Hilbert 90](/proof/notes?file=src%2FLib%2FGaloisRep%2FHilbert90%2FUnitaryHilbert90.lean#l88-unitary_hilbert90_at_level)

$K=L$ 内的扭共轭保持是否属于 $L$，因为 $L$ 在 $\sigma$ 下稳定且左右乘子都在 $L$。对匹配所需的 $\sigma$ 固定特征多项式 $P$，取特征多项式为 $P$ 的 $g$，它来自 $j(\operatorname{supp}(1_L\circ j))$ 或 $\mathrm{Nm}_\sigma(\operatorname{supp}1_L)$。第一种直接给 $g\in L$，第二种由 $L$ 的稳定性及乘法封闭性给出。定义 $Q(r)(X)=r(v(X-1))$，其中系数经 $\iota$。于是 $Q(r)(g)=\iota(r(Y_g))$。特征多项式在多项式求值下的整除关系表明，若 $P(A)=0$，则 $r(Y_g)$ 的特征多项式经 $\iota$ 后消去 $Q(r)(A)$。同一变换和首一性把 $P$ 的 $\sigma$ 不变性传给 $Y_g$ 的特征多项式，使其在 $\tau$ 下不变。由提升的酉性得 $Y_g^*(1+mY_g)=-Y_g$。对可逆的 $1+mY_g$ 应用扭曲根引理的参数 $k=1$ 情形。在任意上述 $A$ 的坐标 $v(A-1)$ 处，$1+mz'$ 与 $1+mz$ 互逆；若该矩阵坐标还满足上面的共轭转置等式，则 $1+mz$ 的扭曲范数满足引理的根关系。取所求多项式为 $Q(1+mz)$。 [多项式矩阵求值后的特征多项式整除](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FValuedMatrix.lean#l31-charpoly_dvd_charpoly_aeval_comp) · [扭曲根的构造](/proof/notes?file=src%2FLib%2FGaloisRep%2FHilbert90%2FUnitaryHilbert90.lean#l28-exists_twisted_root)

由 $(1-u)m=0$，此多项式在 $(1-u)$ 部分为一。为检验行列式，将前段的消去关系用于 $r=-z,-z'$。相应特征多项式由于整除来自 $O$ 的首一多项式的幂而系数整，由 $O$ 在 $R$ 中整闭，系数来自 $O$。其反转多项式在 $m$ 与零的值之差被 $m$ 整除，分别给出 $\det(1+mz)$ 及其逆各为 $1$ 加上 $M$ 的倍数，因 $M\mid m$。两者互逆，故由题设属于 $D$。对酉矩阵 $\gamma$，Cayley–Hamilton 使 $P(\gamma)=0$，且 $X_\gamma=v(\gamma-1)$ 满足 $X_\gamma^*(1+mX_\gamma)=-X_\gamma$。$Q$ 与扭曲范数交换，因为 $v$ 被 $\sigma$ 固定且 $\iota$ 与两个作用相容。由 exists_twisted_root 的关系得所需范数根商等式。

最后，若 $\gamma\in L$ 且 $a$ 满足所给根商关系，取 $Y_\gamma$ 及 $Z=(1+mz)(Y_\gamma)$、$Z'=(1+mz')(Y_\gamma)$，有 $Z'Z=1$。在根商等式右乘 $(Z')^*$ 并取 $v$ 倍，可将 $v(a-1)$ 写作 $u(z(Y_\gamma)+Zz'(Y_\gamma)^*)$ 的像，因此 $a\in L$。由稳定性，$a\in L$ 又推出其范数属于 $L$。故当 $j(g)=\mathrm{Nm}_\sigma(a)=\gamma$ 时，两指标值相同。若 $\delta$ 的范数为 $\gamma$ 且其指标非零，则 $\delta\in L$，其范数和 $a$ 也属于 $L$，所以 $a^{-1}\delta\in L$。这完成匹配的两项条件。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FOrbitClassSum.lean&view=source&end=109#L58)

### L113 exists_isUnit_sub_star

CM 共轭不同于恒等（complexConj_ne_one），故存在 $z$ 不被共轭固定。数域中每个非零元可逆，因而 $z-\bar z$ 是单位。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FOrbitClassSum.lean&view=source&end=114#L113)

### L123 classSum_card_orbit

设 $\iota:H\hookrightarrow G$ 的像为点 $e$ 的稳定子，$\Delta,L$ 分别为 $\Gamma,K$ 的逆像。固定 $g\in G$，令 $S(g)=\Gamma e\cap gKe$。对双陪集代表 $d\in\Delta\backslash H/L$，令 $T(g,\iota(d))=\{\gamma\in\Gamma:g^{-1}\gamma\iota(d)\in K\}$，它是有限传送集合。每个 $\gamma$ 在点 $\gamma e$ 记权 $1/|\operatorname{Aut}_L(d)|$，其中 $\operatorname{Aut}_L(d)=\Delta\cap dLd^{-1}$。该点同时属于 $\Gamma e$ 和 $gKe$，因为 $\iota(d)e=e$。反过来，若 $y=ae=gke$，其中 $a\in\Gamma,k\in K$，则 $a^{-1}gk$ 固定 $e$，可写作 $\iota(h)$。任何在点 $y$ 计数的 $\gamma$ 唯一写作 $a\iota(b)$，其传送条件成为 $b\in\Delta$ 且 $h^{-1}bd\in L$。这只在 $d$ 与 $h$ 同一双陪集时有解，此时解集是与稳定子 $\operatorname{Aut}_L(d)$ 等势的陪集。因此 $S(g)$ 中每点的总权为 $1$。 [双陪集传送集合的有限性及计数](/proof/notes?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean#l64-exists_transporter)

对所有点求和，得 $f(g)=\sum_d |T(g,\iota(d))|/|\operatorname{Aut}_L(d)|$。再对 $\Gamma\backslash G/K$ 作加权求和并交换两个有限和。对固定 $d$，只有 $g$ 与 $\iota(d)$ 同一个双陪集时传送者非空，此时计数为 $\operatorname{Aut}_K(g)$ 的阶，消去外层倒数权。留下 $\sum_d 1/|\operatorname{Aut}_L(d)|$，正是 $\mathrm{classSum}(\Delta,L,1)$。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FOrbitClassSum.lean&view=source&end=140#L123)
