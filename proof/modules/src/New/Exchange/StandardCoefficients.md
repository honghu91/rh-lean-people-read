# 中心系数的消失推出标准数据的消失

### L18 IsEquivariantLift.apply_stdColDatum_eq_zero

设 $\mathcal D$ 是适配分裂下的等变 theta 提升，$M$ 为其有限数据空间，且其中含有适配标架的标准列数据 $\Psi_0$。假设对该数据的中心系数已知两类消失。一类是在 Gram 矩阵恰为 $V'$ 的型、且有限框架可经整换基成为标准正交框架时的消失。另一类是在可逆 Gram 矩阵不属于 $V'$ 的实符号类时的消失。要证 $\mathcal D$ 消去每个整参数的标准列数据。

**将函数消失化为线性系数判据。** 从等变提升构造中心系数线性泛函。对适配标架的剪切，泛函按相应加法角色取值，剪切数据仍在 $M$。由标准数据的有限 Fourier 生成引理，只须证明所有在整本原频率测试为零的相应系数足以检测 $\mathcal D$ 的核。确实，先在有理点乘支撑外有限点的稠密集上计算。自守性消去有理点。中心的紧加法商上的 Fourier 系数确定连续函数，故只要这些系数都为零，函数在该稠密集上就为零。[中心系数的线性实现](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FEquivariantCoefficients.lean#l191-isequivariantliftexists_linear_centrecoeff) · [标准数据的 Fourier 生成](/proof/notes?file=src%2FNew%2FExchange%2FStableSpaces.lean#l57-integralframepartner_mem_of_unimodular_vanishing) · [Lean 源码 · 稠密集与 Fourier 唯一性](/?file=src%2FNew%2FExchange%2FStandardCoefficients.lean&view=source&end=34#L25)

**把本原频率移到基础情形。** 在中心上出现的频率 $T$ 满足 $T^*=-T$，可写作固定非零纯虚元素 $\jmath$ 乘 Hermitian 矩阵。局部本原性给 $\det T\ne0$。将两条适配分裂重排成附加直线在前的形式，并用 Freitag 的中心系数归约。为核对归约的剪切条件，将等变律写到相应标架的行块上。对角加法角色在所用剪切上平凡，由剪切不变性将平移后的系数还原为原系数。于是只需验证局部 Gram 指标整且逆也整的基础情形。[中心系数的 Freitag 归约](/proof/notes?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FSingularForms.lean#l248-freitag) · [Lean 源码 · 检查频率类型和剪切不变性](/?file=src%2FNew%2FExchange%2FStandardCoefficients.lean&view=source&end=54#L35)

对于基础情形，在分裂支撑读取归约得到的整 Gram 数据，在补集使用已有的整数据。共轭位点的整性由 Hermitian 对称传递，所以将两部分沿阿代尔幂等元拼合以后，矩阵及逆都整。于是可用整的标准正交化选择有限框架。固定的尺度 idèle 将中心频率的不同理想因子消去，留下 Hermitian 指标 $\beta=T/\jmath$。

若 $\beta$ 在无穷位属于 $V'$ 的符号类，就用上述有限框架构造一个与 $V'$ 同符号的空间。空间移动定理给出有理换基与酉框架，将这一系数化为以 $V'.J$ 和整标准正交框架为数据的系数。第一类假设使它为零。若 $\beta$ 不属于该实符号类，则用第二类假设。由此所有需要的基础系数消失，从而得到所求的标准列数据消失。[Lean 源码 · 拼合整框架、校正尺度及分支消失](/?file=src%2FNew%2FExchange%2FStandardCoefficients.lean&view=source&end=78#L55)

[Lean 源码](/?file=src%2FNew%2FExchange%2FStandardCoefficients.lean&view=source&end=78#L18)
