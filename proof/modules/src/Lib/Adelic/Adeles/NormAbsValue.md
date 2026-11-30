# 有限伊代尔的范数与局部赋值

设 $L/K$ 为数域扩张。用 $|y|_{F,f}$ 表示数域 $F$ 上有限伊代尔 $y$ 的模，即各有限位点归一化绝对值的乘积。用 $N_{L/K,f}$ 表示有限阿代尔范数在伊代尔上的诱导映射。 [有限伊代尔的模](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdelicModulus.lean#l34-finideleabs "从这组定义或引理的第一条中文小节开始")

### L16 finIdeleAbs_adeleNorm

设 $h$ 是 $L$ 的类数。由类群的有限性及伊代尔到理想类的映射，任意有限伊代尔 $y$ 都满足 $y^h=\mathrm{pr}_L(a)u$，其中 $a\in L^\times$，$u$ 在每个有限位点都是局部单位。故 $|u|_{L,f}=1$。阿代尔范数把逐处为单位的伊代尔仍送到逐处为单位的伊代尔，也把 $\mathrm{pr}_L(a)$ 送到 $\mathrm{pr}_K(N_{L/K}a)$。对主伊代尔应用乘积公式的有限部分和范数的塔式公式，得到

$$
|N_{L/K,f}y|_{K,f}^{\,h}
=\big|N_{K/\mathbb Q}(N_{L/K}a)\big|^{-1}
=\big|N_{L/\mathbb Q}a\big|^{-1}
=|y|_{L,f}^{\,h}.
$$

两边的模均为正实数，$h>0$，取 $h$ 次根即得所证。 [类数次幂分解](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FAdeleNorm.lean#l53-pow_classnumber_mem_principal_sup) · [阿代尔范数下的局部单位](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FAdeleNorm.lean#l157-v_adelenorm_eq_one) · [主伊代尔的乘积公式](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdelicModulus.lean#l38-finideleabs_principalidele)

[Lean 源码](/?file=src%2FLib%2FAdelic%2FAdeles%2FNormAbsValue.lean&view=source&end=21#L16)

### L23 norm_localNorm

设 $w$ 是 $L$ 的有限位点，$v$ 是它下方的 $K$ 的有限位点。对 $z\in L_w^\times$，以 $j_w(z)$ 表示在 $w$ 处等于 $z$、在别处等于 $1$ 的伊代尔。局部范数 $N_wz$ 定义为 $N_{L/K,f}j_w(z)$ 在 $v$ 的分量。由相容性引理，$N_{L/K,f}j_w(z)=j_v(N_wz)$。对这两个伊代尔应用前一结论，再分别将它们的模写成唯一可能偏离 $1$ 的局部绝对值，得到 $\lVert N_wz\rVert_v=\lVert z\rVert_w$。 [阿代尔范数与局部范数的相容性（`adeleNorm_mem_Ohat`）](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FAdeleNorm.lean#l145-adelenorm_mem_ohat) · [阿代尔范数与局部范数的相容性（`adeleNorm_locIdele`）](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FAdeleNorm.lean#l151-adelenorm_locidele) · [阿代尔范数与局部范数的相容性（`localNorm`）](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FAdeleNorm.lean#l142-localnorm) · [单处伊代尔的模](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdelicModulus.lean#l42-finideleabs_locidele) · [有限伊代尔的模相等](#l16-finideleabs_adelenorm)

[Lean 源码](/?file=src%2FLib%2FAdelic%2FAdeles%2FNormAbsValue.lean&view=source&end=24#L23)

### L26 v_localNorm

假设 $q_w=q_v^f$。对非零局部元 $a$，设 $\operatorname{ord}_w(a)$ 为均匀化元取值 $1$ 的加法赋值，则 $\|a\|_w=q_w^{-\operatorname{ord}_w(a)}$。上一引理给出

$$
q_v^{-\operatorname{ord}_v(N_wz)}
= q_w^{-\operatorname{ord}_w(z)}
= q_v^{-f\operatorname{ord}_w(z)}.
$$

由 $q_v>1$ 得 $\operatorname{ord}_v(N_wz)=f\operatorname{ord}_w(z)$。换回共同值群中的乘法赋值，就是 $v_v(N_wz)=v_w(z)^f$。 [局部绝对值与赋值的关系](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdelicModulus.lean#l20-norm_locfield_eq_q_zpow) · [局部范数保持绝对值](#l23-norm_localnorm)

[Lean 源码](/?file=src%2FLib%2FAdelic%2FAdeles%2FNormAbsValue.lean&view=source&end=28#L26)
