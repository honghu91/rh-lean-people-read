# 倾斜系数的比较与支集公理

### L21 locConstToTilt

对测试环 $R$，从 $\operatorname{Spec}R$ 到 $\operatorname{Spec}R[1/p]$ 的局部常值函数限制是双射。单射来自泛纤维在 $\operatorname{Spec}R$ 中稠密，这里 $R\to R[1/p]$ 单射。满射由 `locConst_comap_surjective`，它使用测试环对局部化的可比性。此双射关于测试箭头自然。

先用反向双射把函数延到 $\operatorname{Spec}R$，再限制到 $\operatorname{Spec}(R/p)$。`exists_ringHom_of_locallyConstant` 把该函数读成 $R/p$ 的元素 $u$，它在每个素处局部化后的值就是函数值。函数值在 $\mathbb F_p$，满足 $z^p=z$，故 $u^p=u$，常序列 $(u,u,\ldots)$ 定义 $R^\flat$ 的元素。映射保持 $\mathbb F_p$ 代数结构。为验证自然性，逐坐标在目标各素处的局部化中检验，两条路线都给拉回函数在该处的值，然后用 `toPiLocalization_injective` 回到原环。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FPrimitive%2FTiltedTheory.lean&view=source&end=35#L21)

### L39 oFlatLocConst

对普通测试环 $A$ 先取 $\operatorname{Spec}A$ 上的局部常值 $\mathbb F_p$ 值函数环，再沿 $\mathbb F_p\to\mathcal O^\flat$ 张量变换标量。箭头也由局部常值函数的拉回及张量诱导。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FPrimitive%2FTiltedTheory.lean&view=source#L39)

### L43 primitiveMap

把 L21 的 $\mathbb F_p$ 代数映射用标量变换的伴随转置延到 $\mathcal O^\flat$。在测试的泛纤维函数环上，这把 $a\otimes f$ 送到 $a$ 乘 $f$ 的常序列像。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FPrimitive%2FTiltedTheory.lean&view=source#L43)

### L51 tiltTheory

对 $p$ 进测试 $c$，写 $R$ 为其整数环，$I\subset R[1/p]$。令 $J\subset R^\flat$ 为 `nearZeros` 理想。$y$ 在 $J$ 中，表示存在 $a\in I$，使凡将 $1-a$ 送到泛纤维单位的测试箭头 $g$，均有 $g^\flat(y)=0$。若 $g$ 消去 $I$，就符合每个这样的可逆条件，因而 $g^\flat$ 唯一经 $R^\flat/J$ 分解。

反过来，若 $g^\flat$ 消去 $J$，取 $b\in I$，在泛纤维中以整数环元素 $r$ 的像乘一个单位表示 $b$。对每个 $n$，由测试环的可比性取幂等元 $e$，使 $r\mid ep^n$ 且 $p^n\mid(1-e)r$。因 $p$ 在泛纤维可逆，$e$ 的泛纤维像在 $I$ 中。其模 $p$ 的常序列在 $J$，因为在使 $1-e$ 可逆的测试箭头下，$1-e$ 作为可逆幂等元等于 $1$，所以 $e$ 在泛纤维乃至整数端都成为零。由 $g^\flat$ 消去常序列，得 $g(e)$ 模 $p$ 为零。Hensel 性把 $g(e)$ 放进 Jacobson 根，故 $1-g(e)$ 可逆。将 $g$ 应用于第二个整除式，便得到 $p^n\mid g(r)$。对每个 $n$ 都成立，由 $p$ 进分离性 $g(r)=0$，因此 $g$ 消去 $b$。

$R^\flat/J$ 完美。若 $y^n$ 在 $J$，用同一个 $a$ 并利用目标倾斜环约化，可由 $g^\flat(y)^n=0$ 推出 $g^\flat(y)=0$，所以 $J$ 是根理想。商特征为 $p$，Frobenius 满射性由 $R^\flat$ 传给商，加上约化即得完美。因此假设 `IsAcyclicOnPerfect` 适用于这个商。用 `surjective_and_dies_of_quotient_sieve`，以及 $R^\flat\otimes M\to(R^\flat/J)\otimes M$ 的满射性，得到向消去 $I$ 的测试箭头的上同调限制在每次都满射。

若一个系数截面 $x$ 在所有消去 $I$ 的箭头下为零，同一引理使其在 $(R^\flat/J)\otimes M$ 中为零。按张量右正合性，$x$ 落在由 $y\otimes m$、$y\in J$ 生成的子模内。每个生成元在某个由 $1-a$ 可逆给出的邻域上消失，有限线性组合仍如此，由 `nearZeros` 的子模结构。若极大理想含 $I$，则这个 $1-a$ 不在极大理想中，得到在该处的消失条件。最后，系数特征为 $p$，且倾斜与张量保持分割测试环所用的二项积。结合幂等商测试，`hasZariskiDescent_genericOver` 给 Zariski 下降。这些性质构成所需的 `Theory`。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FPrimitive%2FTiltedTheory.lean&view=source&end=76#L51)
