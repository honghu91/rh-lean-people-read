# 矩阵空间上的双酉群作用

### L19 kroneckerGL

定义可逆矩阵 $A\otimes B$ 的逆为 $A^{-1}\otimes B^{-1}$。Kronecker 积的乘法公式把左右两种复合都化为 $I\otimes I=I$，因此给一般线性群的元素。 [Lean 源码 · 构造 Kronecker 积及双边逆](/?file=src%2FLib%2FWeil%2FDualPair%2FKronecker.lean&view=source&end=20#L17)

### L24 U.kron

设 $SK=I$，矩阵空间的 Hermite 型为 $J=T\otimes K^{\mathsf t}$。对 $g\in U(S)$、$h\in U(T)$，线性作用 $X\mapsto hXg^{-1}$ 在乘积指标下的矩阵为 $h\otimes(g^{-1})^{\mathsf t}$。$h^*Th=T$，而由 $g^*Sg=S$ 取逆再转置得到

$$
\big((g^{-1})^{\mathsf t}\big)^*K^{\mathsf t}(g^{-1})^{\mathsf t}=K^{\mathsf t}.
$$

Kronecker 乘法合并两式，说明此作用保持 $J$。另外 $(g_1g_2)^{-{\mathsf t}}=g_1^{-{\mathsf t}}g_2^{-{\mathsf t}}$，故与 $h$ 一侧的乘法一起给出群同态。 [Lean 源码 · 取逆转置并结合两个酉性条件](/?file=src%2FLib%2FWeil%2FDualPair%2FKronecker.lean&view=source&end=27#L22)

### L29 map_kronecker

Kronecker 积在指标 $((i,k),(j,l))$ 上的矩阵元是 $A_{ij}B_{kl}$。环同态保持乘积，故逐项应用同态与先映射两矩阵再取 Kronecker 积一致。 [Lean 源码 · 比较每个乘积指标上的条目](/?file=src%2FLib%2FWeil%2FDualPair%2FKronecker.lean&view=source&end=30#L29)
