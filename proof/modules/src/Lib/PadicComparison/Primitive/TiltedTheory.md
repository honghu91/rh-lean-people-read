# 倾斜系数的比较与支集公理

### L21 locConstToTilt

对 $p$ 进测试的整数环 $R$，把 $\operatorname{Spec}R$ 上的局部常值函数限制到 $\operatorname{Spec}R[1/p]$ 得双射。$R\to R[1/p]$ 单射，故泛纤维在 $\operatorname{Spec}R$ 中稠密，得到函数限制的单射性。测试环对局部化的可比性给出满射性。此双射对测试箭头自然。 [局部常值函数限制的满射性](/proof/notes?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean#l189-locconst_comap_surjective)

先用反向双射把函数延到 $\operatorname{Spec}R$，再限制到 $\operatorname{Spec}(R/p)$。局部常值函数的求值环同态给出 $R/p$ 的元素 $u$，它在每个素理想处局部化的值是该点的函数值。因函数值在 $\mathbb F_p$，满足 $z^p=z$，在所有局部化上检验得到 $u^p=u$，故常序列 $(u,u,\ldots)$ 定义 $R^\flat$ 的元素。这给保 $\mathbb F_p$ 代数结构的映射。验证自然性时，逐坐标在目标各素理想处的局部化中检验，两条路线都给拉回函数在该处的值，再由到这些局部化之积的映射的单射性得原环中的等式。 [局部常值函数的求值环同态](/proof/notes?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean#l179-exists_ringhom_of_locallyconstant) · [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FPrimitive%2FTiltedTheory.lean&view=source&end=35#L21)

### L39 oFlatLocConst

对普通测试环 $A$ 先取 $\operatorname{Spec}A$ 上的局部常值 $\mathbb F_p$ 值函数环，再沿 $\mathbb F_p\to\mathcal O^\flat$ 张量变换标量。箭头也由局部常值函数的拉回及张量诱导。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FPrimitive%2FTiltedTheory.lean&view=source#L39)

### L43 primitiveMap

把 L21 的 $\mathbb F_p$ 代数映射用标量变换的伴随转置延到 $\mathcal O^\flat$。在测试的泛纤维函数环上，这把 $a\otimes f$ 送到 $a$ 乘 $f$ 的常序列像。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FPrimitive%2FTiltedTheory.lean&view=source#L43)

### L51 tiltTheory

对 $p$ 进测试 $c$，令 $R$ 为整数环，$I\subset R[1/p]$。系数取 $R^\flat\otimes M$，并假设在每个完美 $\mathcal O^\flat$ 代数上无高阶比较障碍，即满足 `IsAcyclicOnPerfect`。令 $J\subset R^\flat$ 为近零理想。$y$ 在 $J$ 中是说存在 $a\in I$，使所有将 $1-a$ 送到泛纤维单位的测试箭头 $g$ 都满足 $g^\flat(y)=0$。若 $g$ 消去 $I$，它将 $1-a$ 送到 $1$，故 $g^\flat$ 唯一经 $R^\flat/J$ 分解。 [局部消失的子模](/proof/notes?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FHodgeTatePairs.lean#l22-padictestnearzeros)

反过来，若 $g^\flat$ 消去 $J$，取 $b\in I$，在泛纤维中以整数环元素 $r$ 的像乘一个单位表示 $b$。对每个 $n$，由测试环的可比性取幂等元 $e$，使 $r\mid ep^n$ 且 $p^n\mid(1-e)r$。因 $p$ 在泛纤维可逆，$e$ 的泛纤维像在 $I$ 中。其模 $p$ 的常序列在 $J$，因为在使 $1-e$ 可逆的测试箭头下，$1-e$ 作为可逆幂等元等于 $1$，所以 $e$ 在泛纤维乃至整数端都成为零。由 $g^\flat$ 消去常序列，得 $g(e)$ 模 $p$ 为零。Hensel 性把 $g(e)$ 放进 Jacobson 根，故 $1-g(e)$ 可逆。将 $g$ 应用于第二个整除式，便得到 $p^n\mid g(r)$。对每个 $n$ 都成立，由 $p$ 进分离性 $g(r)=0$，因此 $g$ 消去 $b$。

$R^\flat/J$ 是完美环。若 $y^n$ 在 $J$ 中，同一个见证 $a$ 在目标倾斜环的约化性下给 $g^\flat(y)^n=0$ 蕴含 $g^\flat(y)=0$，故 $J$ 为根理想。商特征为 $p$，Frobenius 满射性从 $R^\flat$ 传给商，结合约化性得到完美。因此 `IsAcyclicOnPerfect` 适用于该商。商筛引理连同 $R^\flat\otimes M\to(R^\flat/J)\otimes M$ 的满射性给出，在每个次数向消去 $I$ 的箭头所成筛的上同调限制皆满射。 [倾斜环的完美性](/proof/notes?file=src%2FLib%2FCohomology%2FEtale%2FConnectedComponents.lean#l89-padictestisperfecttorsionfree_tilt) · [商筛的满射与消失判据](/proof/notes?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean#l201-surjective_and_dies_of_quotient_sieve)

若系数截面 $x$ 在所有消去 $I$ 的箭头下为零，商筛引理使它在 $(R^\flat/J)\otimes M$ 中为零。按张量右正合性，$x$ 落在由 $y\otimes m$、$y\in J$ 生成的子模内。每个生成元在某个使 $1-a$ 可逆的邻域上消失，而这种局部消失的元素形成子模，故 $x$ 也如此。若极大理想含 $I$，则 $1-a$ 不在极大理想中，得到在该点的消失条件。最后系数特征为 $p$，倾斜和张量保持二项积。结合幂等商测试，得到 Zariski 下降。这些性质构成所需的 `Theory`。 [倾斜保持二项积](/proof/notes?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean#l226-bijective_prod_tilt) · [泛纤维测试上的 Zariski 下降](/proof/notes?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FGenericFibreTests.lean#l158-haszariskidescent_genericover) · [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FPrimitive%2FTiltedTheory.lean&view=source&end=76#L51)
