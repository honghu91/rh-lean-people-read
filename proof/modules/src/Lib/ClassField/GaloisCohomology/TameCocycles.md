# 温和余循环的检测与局部长度

### L25 localCocycles

取 $S$ 为全体有限处，用 Selmer 模保留余循环、局部常值和关系 $L$。沿分解群的包含映射限制函数，这是一个线性映射。取该 Selmer 模在线性映射下的像，便得到所定义的局部余循环模。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FTameCocycles.lean&view=source&end=26#L25)

### L32 affineAction

因 $\rho(g)$ 可逆，$v\mapsto c(g)+\rho(g)v$ 是由可逆线性变换与平移复合而成的置换。先后施行 $h,g$ 得到 $c(g)+\rho(g)c(h)+\rho(gh)v=c(gh)+\rho(gh)v$，使用了余循环等式。又 $c(1)=0$，故这是群作用。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FTameCocycles.lean&view=source&end=33#L32)

### L36 cocycle_apply_inv

在余循环等式中取两个单位元，消去一项得 $c(1)=0$。再对 $g^{-1}g=1$ 展开，有 $c(g^{-1})+\rho(g^{-1})c(g)=0$，移项得所求。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FTameCocycles.lean&view=source&end=37#L36)

### L44 tame_affineAction

限制 L32 的仿射作用到惯性群。局部常值使 $c(g)=c(1)=0$ 对充分靠近 $1$ 的 $g$ 成立，同一处 $\rho(g)=1$ 由假设可保证。因此仿射作用的惯性核是开的。对惯性元素 $g$，$g^m$ 的线性部分是恒等，故其仿射作用是平移。平移的 $\ell^M$ 次迭代为恒等，因为 $\ell^M$ 消去 $B$。所以所有惯性元素的仿射作用的 $m\ell^M$ 次幂均为恒等。

由温和惯性引理，因 $m\ell^M$ 在 $A$ 为单位，$\gamma$ 的仿射作用是所选温和生成元的仿射作用的某个幂。如果 $c$ 在生成元上取零，则生成元固定向量 $0$，其各次幂也固定 $0$，故 $c(\gamma)=0$。同一惯性引理给 $F(\phi)F(\gamma)F(\phi)^{-1}=F(\gamma)^k$，其中 $F$ 为仿射作用、$\phi$ 为 $k$-Frobenius。由 $k\equiv1\bmod m\ell^M$，右端等于 $F(\gamma)$，所以两作用交换。 [`tame_inertia`](/proof/notes?file=src%2FLib%2FClassField%2FLocal%2FArtinMapAtPlace.lean#l254-isplaceovertame_inertia) [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FTameCocycles.lean&view=source&end=50#L44)

### L55 length_localCocycles_le

令 $Z$ 为局部余循环模，$Z_0$ 为在温和生成元上取零的子模。取值映射给 $Z/Z_0\hookrightarrow B^n$。对 $Z_0$ 中的限制余循环，选来自全局的代表 $c$。L44 给出 $c$ 在 $A$ 的惯性群上为零。取任一算术 Frobenius $\phi$。因为 $\gamma$ 和 $\phi^{-1}\gamma\phi$ 都在惯性群中，分别按 $\gamma\phi$ 与 $\phi(\phi^{-1}\gamma\phi)$ 展开，取值分别为 $\rho(\gamma)c(\phi)$ 与 $c(\phi)$。所以 $c(\phi)$ 属于 $\ker(\rho(\gamma)-1)$。这个取值只依赖限制余循环。若取值为零，则余循环的零点集合是一个开子群，因而也是闭子群。它包含惯性与 Frobenius，故包含整个分解群。因此在 Frobenius 取值将 $Z_0$ 单射到 $\ker(\rho(\gamma)-1)$。对子模与商的长度相加，再用两处单射，得所求不等式。 [惯性和 Frobenius 检测分解群](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FDecompositionLocal.lean#l193-isplaceoverdecompgroup_le) · [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FTameCocycles.lean&view=source&end=62#L55)

### L69 exists_conj_side_detects

若 $v=P$，选恒等一侧和 $A'=A$。Selmer 成员给局部常值的余循环，且 $\rho$ 在该惯性群上平凡。$P$ 在 $\ell$ 外使 $\ell^M$ 在 $A$ 为单位，故 L44 取 $m=1$ 可用。由生成元上的零值，$c$ 在 $A$ 的惯性群上为零。这可传播到 $v$ 上方任意处：将其惯性元素 $g$ 共轭为 $s g s^{-1}$，使之在 $A'$ 的惯性群内。因 $\rho(g)=1$ 且 $c(s g s^{-1})=0$，对 $g s^{-1}=s^{-1}(s g s^{-1})$ 两次展开，得 $c(g)+c(s^{-1})=c(s^{-1})$，故 $c(g)=0$。若还在 Frobenius 上为零，由 L55 所用的 `decompGroup_le`，零点开子群就包含 $A'$ 的分解群。

若 $v=\bar P$，取共轭一侧及共轭处 $A'=\bar A$。设 $\theta$ 为复共轭诱导的自同构。由 L36，在 $(\theta\gamma)^{-1}$ 为零等价于在 $\theta\gamma$ 为零。用 $c\circ\theta$ 和 $\rho\circ\theta$ 在原处 $A$ 应用 L44；惯性作用平凡，因为 $\theta$ 将该惯性群送到 $A'$ 的惯性群。这给 $c$ 在 $A'$ 的惯性群上为零，由上面的传播论证覆盖 $v$ 上方各处。若 $c((\theta\phi)^{-1})=0$，L36 给 $c(\theta\phi)=0$，且 $\theta\phi$ 是共轭处的算术 Frobenius。于是同一分解群论证适用。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FTameCocycles.lean&view=source&end=84#L69)
