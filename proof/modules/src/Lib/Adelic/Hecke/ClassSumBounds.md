# Weyl 赋值范数和 Gram 范数下的 Hecke 类和

固定有限型的双陪集空间 $\Gamma\backslash G/K$。记 $x_c$ 为类 $c$ 的代表元，$m_c=|\operatorname{Aut}(x_c)|$。类和为 $\sum_c m_c^{-1}f(x_c)$。每个 $m_c$ 都是正整数。

### L20 weylGauge_classSum_le_one

固定求范数的位置 $g$，设 $A$ 是每个 $m_c$ 的整数倍，且 $N_g(bf(x))\le1$ 对每个 $x\in G$ 成立。满足 $N_g(\xi)\le1$ 的向量在加法下封闭，并且包含零。将类和乘以 $Ab$，得到

$$
(Ab)\operatorname{classSum}(f)=\sum_c (A/m_c)\, b f(x_c).
$$

每个 $A/m_c$ 是自然数，右侧的每一项因此是整范数单位球中元素的有限重加，整和仍在单位球内。这给 $N_g((Ab)\operatorname{classSum}(f))\le1$。 [类和清除分母后保持加法子幺半群](/proof/notes?file=src%2FLib%2FGLn%2FDual%2FClassSum.lean#l108-smul_classsum_mem) · [Weyl 范数的有限和估计](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FClassReps.lean#l48-weylgauge_sum_le)

[Lean 源码](/?file=src%2FLib%2FAdelic%2FHecke%2FClassSumBounds.lean&view=source&end=24#L20)

### L26 sqrt_weylNormSq_classSum_le

设 $\|\sigma f(x)\|_H\le B$ 对每个 $x\in G$ 成立，其中 $\sigma\in\operatorname{Aut}(\mathbb C)$，$\|\cdot\|_H$ 为 Gram 范数。$\sigma$ 固定有理数，故

$$
\|\sigma\operatorname{classSum}(f)\|_H
\le \sum_c m_c^{-1}\|\sigma f(x_c)\|_H
\le \#(\Gamma\backslash G/K)B .
$$

首个不等式来自三角不等式和齐次性。第二步使用 $0<m_c^{-1}\le1$ 与每项的非负性。 [Gram 范数的三角不等式](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FClassReps.lean#l84-sqrt_weylnormsq_sum_le)

[Lean 源码](/?file=src%2FLib%2FAdelic%2FHecke%2FClassSumBounds.lean&view=source&end=29#L26)
