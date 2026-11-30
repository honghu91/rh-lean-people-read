# 典范半特征标与归一化平移

### L18 canonicalMultiplier

写 $E_B$ 为 $B$ 的 Riemann 型。定义 $\chi_b(x)=\exp(\pi iE_B(bx,x))$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FComplexTheta%2FCanonicalMultiplier.lean&view=source#L18)

### L22 normalizedShift

令 $T_x$ 为 $B$ 的扭转平移。定义 $\widetilde T_x=\chi_b(x)^{-1}T_x$，其中指数函数的值非零，所以倒数存在。 [Lean 源码](/?file=src%2FLib%2FShimura%2FComplexTheta%2FCanonicalMultiplier.lean&view=source#L22)

### L30 thetaShift_prod

在任意 $z$ 处计算左边。平移自变量给出 $\prod_i f_i(A_i z+A_i u)$，因为各 $A_i$ 都线性。扭转平移的指数是所有 $-B_i(A_i u,A_i z)-B_i(A_i u,A_i u)/2$ 的和，其指数等于各指数之积。逐项合并恰得所求乘积。 [Lean 源码](/?file=src%2FLib%2FShimura%2FComplexTheta%2FCanonicalMultiplier.lean&view=source&end=31#L30)

### L38 mem_thetaSpace_iff_normalizedShift

展开 theta 空间，条件是 $f$ 全纯，且对 $l\in L$、任意 $z$ 有
$$
f(z+l)=\chi_b(l)\exp(B(l,z)+B(l,l)/2)f(z).
$$
乘以两个非零因子的倒数可得 $\widetilde T_l f(z)=f(z)$。反向乘回同样的因子，再用逐点相等给出函数相等。 [Lean 源码](/?file=src%2FLib%2FShimura%2FComplexTheta%2FCanonicalMultiplier.lean&view=source&end=39#L38)

### L45 isAppellHumbert_canonicalMultiplier

实部的对称性由假设给出，$\chi_b$ 的指数是纯虚数，故其模为一。半特征标等式中的商 $\chi_b(l+m)/(\chi_b(l)\chi_b(m))$ 展开后，其指数除以 $\pi i$ 为
$$
E_B(bl,m)+E_B(bm,l)=E_B(m,l)+2E_B(bl,m),
$$
其中等式使用给定的伴随关系 $E_B(bu,w)+E_B(u,bw)=E_B(u,w)$ 及交错性。若 $l,m\in L$，则 $E_B(bL,L)$ 的整数性假设使最后一项为偶整数，进入指数后贡献因子 $1$。所以商比等于 $\exp(\pi i E_B(m,l))$，满足 `IsAppellHumbert` 的半特征标条件。 [Lean 源码](/?file=src%2FLib%2FShimura%2FComplexTheta%2FCanonicalMultiplier.lean&view=source&end=49#L45)

### L54 IsAppellHumbert.normalizedShift_normalizedShift

由 `IsAppellHumbert.thetaShift_thetaShift`，未归一化的复合相对 $T_{x+y}$ 有因子 $\exp(\pi iE_B(x,y))$。归一化后再乘 $\chi_b(x+y)/(\chi_b(x)\chi_b(y))$。由双线性，合并后的指数除以 $\pi i$ 为 $E_B(x,y)+E_B(bx,y)+E_B(by,x)$。用伴随关系及交错性，该和为 $2E_B(bx,y)$。因此额外相位恰为 $\exp(2\pi iE_B(bx,y))$。 [扭转平移的复合律](/proof/notes?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean#l158-isappellhumbertthetashift_thetashift) · [Lean 源码](/?file=src%2FLib%2FShimura%2FComplexTheta%2FCanonicalMultiplier.lean&view=source&end=57#L54)
