# 群代数中心幂等元与纯张量

### L12 IsClassFunction.commute

在群元素 $s$ 的系数上比较 $xe$ 和 $ex$。展开后，以 $g$ 重编号两和中的 $x$ 的系数，$e$ 分别在 $g^{-1}s$ 和 $sg^{-1}$ 处取值。这两个群元素共轭，故由类函数假设取值相同，逐系数得到交换性。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FCentralProjections.lean&view=source&end=13#L12)

### L15 asAlgebraHom_eq_sum

群代数作用由 $[s]\mapsto\sigma(s)$ 线性延拓。有限群上可把支撑和扩成全群和，因为支撑之外系数为零。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FCentralProjections.lean&view=source&end=16#L15)

### L22 IsCentralProj

`IsCentralProj` 同时要求 $e^2=e$，以及 $e$ 的系数在共轭类上常值。由 L12，后一个条件使它与每个群代数元素交换。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FCentralProjections.lean&view=source#L22)

### L26 piTensorElem

把 $(x_i)_i$ 送到在 $(s_i)_i$ 处系数为 $\prod_i(x_i)_{s_i}$ 的群代数元素。有限积群中，卷积对每个分量独立求和，展开有限乘积即得乘法相容。单位在每因子只在 $1$ 有系数 $1$，所以其像也是单位。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FCentralProjections.lean&view=source&end=27#L26)

### L32 asAlgebraHom_piTensorElem_mulSingle

当 $j\ne i$ 的因子都是群代数单位时，纯张量的系数只有在所有 $j\ne i$ 处 $s_j=1$ 才可能非零，而且这时系数为 $x$ 在 $s_i$ 处的系数。沿单分量嵌入重编号 L15 的群和，恰得到限制表示的群代数作用。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FCentralProjections.lean&view=source&end=35#L32)

### L37 piTensorElem_apply_eq_zero

把张量族分解为第 $i$ 分量换成 $1$ 的族，乘以仅第 $i$ 分量等于 $x_i$ 的族。L26 保持乘法，因此在作用时右因子先作用。由 L32 和假设它杀掉 $v$，故全纯张量也杀掉 $v$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FCentralProjections.lean&view=source&end=39#L37)

### L41 piTensorElem_mul_eq_zero

L26 的乘法性把乘积写成分量乘积族的纯张量。其每个系数都是分量系数的积，而第 $i$ 个分量为零，故所有系数为零。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FCentralProjections.lean&view=source&end=42#L41)

### L46 IsCentralProj.one_sub

由 $e^2=e$，展开得 $(1-e)^2=1-e$。群代数单位的系数是单位元的指示函数，也是类函数，因此减去 $e$ 后仍为类函数。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FCentralProjections.lean&view=source#L46)

### L48 IsCentralProj.map

沿系数方向的环映射保持幂等恒等式。各共轭点原系数相同，取系数像后仍相同，故保持类函数条件。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FCentralProjections.lean&view=source#L48)

### L50 IsCentralProj.piTensorElem

各分量幂等，所以由 L26 的乘法性，纯张量也幂等。共轭在积群上逐分量进行，各分量系数因此不变，系数的乘积也不变。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FCentralProjections.lean&view=source&end=51#L50)
