# 秩一提升的 Galois 共轭与范数

[秩一 theta 核、提升和归一化的定义](/proof/notes?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean)

### L13 LValueData.map_trivialLift

固定没有扭转位点的层数据 $S$、目标维数 $2m$ 和自同构 $\sigma\in\operatorname{Aut}(\mathbb C/K)$。设 $X$ 为层数据为 $S$ 的秩一提升数据，$e$ 为 $\sigma$ 对无穷位的置换。令 $Y$ 的 jet 次数按 $e^{-1}$ 重排，有限角色取 $\sigma$ 逐点作用于 $X$ 的有限角色所得的值。令 $D_{\mathrm{jet}}=\sum_\tau\mathrm{jetDeg}_X(\tau)$。要证有与 $X$ 无关的 $t,\ell,u$，使任意群点和坐标都满足

$$
\sigma\!\left(\mathrm{per}^{D_{\mathrm{jet}}}\Xi_X(h)_i\right)
=t^{D_{\mathrm{jet}}}\ell\,b_Y(u)\,M_\sigma(h)\,
\Xi_Y(h)_{e^{-1}i},
\qquad |t|=\Omega^{-1/2},\quad \ell\ne0,
$$

其中 $M_\sigma(h)$ 是有限 Weil 乘子的共轭比。

用 jet 共轭定理选择半线性映射 $L$，它把尺度为 $\mathrm{per}$ 的原 jet 变成尺度为 $t$ 的共轭 jet，并重排无穷位。对有限 Weil 作用，交换 $L$ 与算子会提出该算子的乘子共轭比。对层 datum 和真空的乘积，$L$ 把 datum 系数逐点共轭，再施加固定平移与非零标量 $\ell$。这里 $Q$ 为空使共轭后的剩余 datum 正好是 $Y$ 的 datum。

把上述关系逐项代入源秩一群的类和。固定平移可在类和里换元，留下有限角色 $b_Y(u)$。提取 Schur 系数时，变量重排只是把权表示的基按同一个 $e$ 重新编号。齐次次数 $D_{\mathrm{jet}}$ 提出 $t^{D_{\mathrm{jet}}}$。源与目标的有限乘子中依赖源类代表的部分由秩扭转角色抵消，剩下 $M_\sigma(h)$。合并各项得到所需共轭式。[半线性 jet 共轭定理](/proof/notes?file=src%2FNew%2FCurve%2FConjugatesOfJets.lean#l164-parametersexists_semilinear_isjetconjugate) · [Lean 源码 · 类和、Schur 系数与乘子](/?file=src%2FNew%2FExchange%2FAlgebraicPartConjugates.lean&view=source&end=47#L8)

### L52 Data.Pair.log_norm_map_norm_sq_trivialLift

固定目标秩 $2z\ge4$ 和自同构 $\sigma$，采用平凡扭转。对一对角色数据 $p$，令 $\lambda_\tau=p.c(\tau)-p.z$。由 L13，提升坐标的 $\sigma$ 共轭等于共轭角色的提升乘一个共同系数和随群点变化的乘子。在平方范数的内积中，线性一侧用 $\sigma$，共轭线性一侧用 $\mathrm{conj}\circ\sigma\circ\mathrm{conj}$。两侧位点重排相同，依赖群点的 Weil 乘子在内积中相消。共同系数含有模为一的角色值，故按模取值后只保留两个固定半线性常数和 jet 尺度，并乘以共轭角色提升的普通平方范数。

两个 jet 尺度各有模 $\Omega^{-1/2}$。原提升另乘 $\bar\pi_G$ 的 jet 次数幂，在两侧合成模 $g^{\sum_\tau\lambda_\tau}$。故这部分的对数为 $-\sum_\tau\lambda_\tau\log(\Omega/g)$。共轭角色的 Rallis 范数式包含 hook 常数 $\prod_\tau\lambda_\tau!$。固定的层阶、真空归一化和两个半线性常数合入与 $p$ 无关的常数 $c$，于是

$$
\log\left|\sigma(\|\Xi\|^2)\right|
=c+r+\sum_\tau\!\left(\log(\lambda_\tau!)
-\lambda_\tau\log(\Omega/g)\right).
$$

余项 $r=\log\dim(\mathrm{Weyl})+\log|L^S(z,\nu^{-1})|$。由 $z\ge2$ 和 Euler 系数的模界，$L$ 值非零且其模的对数绝对值至多 $4f$。又维数至少为 $1$，所以 $r\ge-4f$。若各 $\lambda_\tau=0$，权表示的基由单个常向量张成，维数为 $1$，遂也有 $r\le4f$。 [共轭平方范数的配对恒等式](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean#l150-levelplacesmap_inner_self_eq) · [Rallis 范数式](/proof/notes?file=src%2FNew%2FExchange%2FCharacterLiftNorm.lean#l191-lvaluedatainner_triviallift_self_eq_l) · [Euler 乘积的非零性与对数界](/proof/notes?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean#l225-abs_log_norm_eulerprod_le) · [Lean 源码 · 合并尺度、阶乘与余项](/?file=src%2FNew%2FExchange%2FAlgebraicPartConjugates.lean&view=source&end=81#L49)
