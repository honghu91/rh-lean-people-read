# 系数映射的唯一性与导出作用的酉伴随

### L17 HCParam.IsKHighest.coeffMap_eq_zero

设 $x$ 为 $K$ 最高向量，模满足间隙和酉 Casimir 条件。令 $F_s$ 为从 $x$ 生成的滤过。系数映射 $c$ 沿右乘一参数群满足微分公式，并且 $\|c_g(v)\|\le D\|v\|$ 对所有 $g,v$ 成立。若 $c_1$ 在每个 $F_s$ 上为零，则 $c_g(x)=0$ 对所有 $g$ 成立。

先固定 $g,Y$，设 $c_g$ 已在所有层上为零。对 $v\in F_s$ 写 $f_v(t)=c_{g\exp(tY)}(v)$。其导数为 $f_{\rho(Y)v}(t)$，而 $\rho(Y)v\in F_{s+1}$。取整数 $R$ 上界最高权各坐标的绝对值，置 $T_s=R+1+s$、$K=(N+1)^4\|Y\|_{\rm op}$，则 $\|\rho(Y)v\|\le KT_s\|v\|$。 [系数映射的微分条件](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean#l237-glmoduleiscoeffmap) · [滤过上的线性增长界](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirGrowth.lean#l68-hcparamiskhighestnorm_apply_le_of_mem_filtration)

令 $u(t)=\exp(-e(K+1)t)$。对自然数 $m$，在 $0\le t\le1$ 上比较 $\|f_v(t)\|$ 与障碍函数

$$
B_{m,s,v}(t)=\exp(T_s-mu(t))\big(|D|\|v\|+1\big).
$$

在 $t=0$，$f_v(0)=0$。如果在某一点有 $\|f_v(t)\|=B_{m,s,v}(t)$，统一范数界给 $B_{m,s,v}(t)\le |D|\|v\|<|D|\|v\|+1$，故 $mu(t)>T_s$，从而 $s<m$。这允许对 $m-s$ 作归纳，在第 $s+1$ 层使用已证的障碍函数界。 [Lean 源码 · 建立障碍函数并在接触点验证递归量下降](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FAnalyticVectors.lean&view=source&end=31#L21)

写 $A_v=|D|\|v\|+1$，$E=\exp(T_s-mu(t))$。归纳及增长界给 $\|f'_v(t)\|\le eE(KT_s(A_v-1)+1)$。障碍函数的导数是 $eE(K+1)mu(t)A_v$，严格大于此上界，因为 $mu(t)>T_s\ge1$。所以范数无法向上越过障碍。固定 $t=1$ 后令 $m\to\infty$，右端趋于零，得到 $c_{g\exp(Y)}$ 也在每个 $F_s$ 上为零。最后将任意群元表示为两个指数的积，从单位元连续使用两次此结论，并取 $x\in F_0$。 [Lean 源码 · 导数比较、几何衰减与两次延拓](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FAnalyticVectors.lean&view=source&end=36#L26) · [酉群的两个指数分解](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean#l239-exists_eq_expu_mul_expu)

[Lean 源码](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FAnalyticVectors.lean&view=source&end=36#L17)

### L38 IsDerivedAction.isCoeffMap

设 $\iota(\rho(Y)v)$ 是 $\pi(\exp(tY))\iota(v)$ 在 $0$ 的导数，$\phi$ 是连续线性映射。用 $\exp(tY)=\exp(t_0Y)\exp((t-t_0)Y)$，将 $t_0$ 处的求导化到零点。再在导数上施加 $\phi\pi(g\exp(t_0Y))$，得到 $c_g=\phi\pi(g)\iota$ 满足系数映射的微分条件。 [Lean 源码 · 平移参数并复合连续线性映射](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FAnalyticVectors.lean&view=source&end=42#L38)

### L49 IsUnitaryRep.exists_innerProductSpace

用不变的正定 Hermite 形式 $B$ 给底层复向量空间定义内积，赋予范数 $\|x\|_B=\sqrt{\operatorname{Re}B(x,x)}$。所得内积空间与原向量空间之间的线性同构 $j$ 在底层是恒等映射，满足 $\langle jx,jy\rangle=B(x,y)$。不变性使 $\|j\pi(g)x\|=\|jx\|$。 [Lean 源码 · 从正定形式构造内积空间并比较范数](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FAnalyticVectors.lean&view=source&end=52#L46)

### L54 IsUnitaryRep.form_apply_eq_form_inv_apply

对 $B(x,\pi(g)y)$ 的两个变量同时作用 $\pi(g^{-1})$，由不变性得到 $B(\pi(g^{-1})x,y)$。 [Lean 源码 · 用逆元的不变性移过群作用](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FAnalyticVectors.lean&view=source&end=55#L54)

### L59 IsDerivedAction.form_E_eq_sign_mul

对实酉 Lie 代数中的 $Y$，在 $t=0$ 对 $B(\pi(\exp(tY))\iota(v),\iota(w))=B(\iota(v),\pi(\exp(-tY))\iota(w))$ 求导。得到

$$
B(\iota(\rho(Y)v),\iota(w))=-B(\iota(v),\iota(\rho(Y)w)).
$$

令 $\delta=\varepsilon_a\varepsilon_b$。矩阵 $E_{ab}-\delta E_{ba}$ 与 $i(E_{ab}+\delta E_{ba})$ 都在实酉 Lie 代数中。分别代入斜伴随恒等式。第二条中，$B$ 第一变量的共轭线性和第二变量的线性使两侧的虚数单位因子异号。约去该因子，再与第一条相加，消去等式左侧的反向矩阵单位和右侧的正向矩阵单位，得到 $B(\iota(E_{ab}v),\iota(w))=\delta B(\iota(v),\iota(E_{ba}w))$。 [Lean 源码 · 微分群不变性并代入两组实酉方向](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FAnalyticVectors.lean&view=source&end=65#L59)
