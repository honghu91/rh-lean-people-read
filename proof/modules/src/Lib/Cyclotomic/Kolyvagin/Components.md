# 圆分扭转与带零条件的余循环

### L17 cycPowDirichlet

把 $\ell$-进圆分特征延到 $O^\times$，取其 $e$ 次幂，再乘以模 $N$ 圆分特征沿 $\psi$ 得到的单位特征。两因子都是群同态，给出 $\Upsilon=\mathrm{cyc}_\ell^e\psi$。 [Lean 源码](/?file=src%2FLib%2FCyclotomic%2FKolyvagin%2FComponents.lean&view=source&end=18#L17)

### L22 vanishingCocycles

取局部常值的 $B$ 值函数，要求 $x(gh)=x(g)+\chi(g)x(h)$ 且 $x$ 在 $s$ 上为零。零函数满足这两个条件。加法可逐项代入余循环等式，数乘也可代入，因为 $O$ 交换，数乘与 $\chi(g)$ 的作用交换。局部常值函数本身构成子模，故这些条件的交仍是 $O$-子模。 [Lean 源码](/?file=src%2FLib%2FCyclotomic%2FKolyvagin%2FComponents.lean&view=source&end=24#L22)

### L28 inertiaOff

取 $\operatorname{Gal}(\Omega/\mathbb Q(\mu_N))$ 中在某个处 $A$ 属于惯性群的元素。要求该处对 $\ell$ 的赋值为 $1$，并且对 $T$ 中的每个素数 $r$ 的赋值都不小于 $1$。也就是说，$A$ 在 $\ell$ 与 $T$ 指定的素数之外。 [Lean 源码](/?file=src%2FLib%2FCyclotomic%2FKolyvagin%2FComponents.lean&view=source&end=29#L28)

### L33 component

在 L22 中取 $\chi=\Upsilon^{-1}$、$B=O/\ell^\nu O$。零条件指定复共轭，并指定圆分核 $\operatorname{Gal}(\Omega/\mathbb Q(\mu_N))$ 与下列两类局部元素的交：$\ell$ 以外处的惯性元素，以及 $\mathrm{shaLocalSet}$ 在 $\ell$ 上指定的局部分解群元素。 [Lean 源码](/?file=src%2FLib%2FCyclotomic%2FKolyvagin%2FComponents.lean&view=source&end=34#L33)
