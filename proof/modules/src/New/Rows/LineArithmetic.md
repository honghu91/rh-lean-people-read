# 比较直线系数的整性与共轭范数

比较构造中，扭转依赖集中在一个标量；其余系数向量仍需控制有限位点的分母和无穷位的大小。下面在每个提升阶段选一个共同的非零缩放，同时给出这两个界。[直线系数的 theta 表达](/proof/notes?file=src%2FNew%2FRows%2FLineCoordinates.lean#l179-datalinemultiplier)

### L20 Data.norm_mul_gProd_pow_mem_modulus

写 $M=(\bar\pi_G)$ 为基本理想，令 $\mathfrak q_\vartheta=\prod_{\mathfrak p\in Q_\vartheta}\mathfrak p$ 为扭转素理想的乘积。由 $g_{\rm prod}=\pi_G\bar\pi_G$ 得 $g_{\rm prod}^c\in M^c$。每个素理想的绝对范数属于该素理想，逐项相乘给 $q_\vartheta=\mathrm{levelNorm}(\vartheta)\in\mathfrak q_\vartheta$。故 $q_\vartheta g_{\rm prod}^c\in M^c\mathfrak q_\vartheta$，即属于扭转模数的理想。 [Lean 源码 · 基本主理想与扭转范数相乘](/?file=src%2FNew%2FRows%2FLineArithmetic.lean&view=source&end=23#L20)

### L30 Data.lineMultiplier_integral_and_small

固定提升指标 $j$。记 $L_{\vartheta,i}(h)$ 为直线系数向量。将定义中的 $\mathrm{carrierXi}$ 展开后，每个坐标是两重类和，项为三个 theta 核的乘积。第一类是共同载体的内部常核，第二类是负附加空间到大空间的常核，第三类由堆叠多项式的坐标给出。最后一类有共同次数 $d$，乘整数 $H>0$ 后，每个多项式在短行坐标所在环上整。用 L20 和定号核估计，分别选三个非零的清分母常数 $c_0,c_1,c_2$。将负定核换成正定核使第二项取共轭并带一个模一系数 $c_{\rm neg}$。令

$$
C=M_k^2\,c_2 H\, c_0\overline{c_1}\,c_{\rm neg},
$$

其中 $M_k$ 是所选有限群阶，两个因子分别消去两重类和的类自同构数。各因子非零，所得 $C$ 与 $i,h,\vartheta$ 无关。[堆叠坐标的共同次数与分母](/proof/notes?file=src%2FNew%2FRows%2FLineCoordinates.lean#l248-dataexists_denom_linepolycoords) · [theta 核清分母](/proof/notes?file=src%2FNew%2FRows%2FMemberKernels.lean#l143-exists_modkernel_integral_bound) · [Lean 源码 · 选择常数并展开两重类和](/?file=src%2FNew%2FRows%2FLineArithmetic.lean&view=source&end=53#L25)

**有限位点的界。** 设 $p\nmid q_\vartheta$，在共轭嵌入 $\iota_p\circ\mathrm{conj}$ 下计算未取共轭的核。为每个有限点选有理左平移，使各点在 $p$ 上方整；分块点同样整。第一、第二核的多项式次数为零，应用清分母界直接得到范数至多一。第三个核的左平移引起双侧多项式代入。把它同所求向量的 Weyl 坐标变换合在一起，堆叠行列式的行列式因子依照 $|\mathrm{DetIndex}_\tau|+\mathrm{bigCharExp}(j)=w_j(\tau)$ 抵消，只剩短行矩阵乘所选有理变换的转置。由于短行原来属于对应的格，变换后每个短行在该处整。因而 $H$ 倍的坐标多项式也整，第三核给范数至多一。每个类自同构群阶整除 $M_k$；用两个 $M_k$ 消去分母，再用非阿基米德三角不等式，得到 $\overline{C L_{\vartheta,i}(h)}$ 的 Weyl 规范至多一。[Lean 有理平移的核公式](/proof/notes?file=src%2FNew%2FRows%2FMemberKernels.lean#l118-modkernel_embfin_mul) · [Lean 源码 · 两层类和和变换后的整性](/?file=src%2FNew%2FRows%2FLineArithmetic.lean&view=source&end=105#L74)

**无扭转时的共轭范数。** 设 $Q_\vartheta=\varnothing$。对任意复自同构，先用 Weyl Gram 对偶范数测试第三核的整个坐标向量。其有限数据为迹角色的和，每个共轭项模至多一，所以系数界为所用剩余一般线性群阶。其多项式在矩阵元模至多 $g_{\rm prod}^4$ 的区域内，由 $H$ 乘堆叠坐标的 Weyl 范数界控制；短基的共轭坐标也满足该区域界。第一、第二核分别用次数零和有限数据界一的共轭估计。将三个界相乘，用两重类和的 Weyl 范数三角不等式，再乘 $M_k^2$。用类数、剩余环阶、$H,d$ 和各秩的尺度界合并对数，得到平方范数至多 $\exp(rB_0)$。[堆叠坐标的共轭范数](/proof/notes?file=src%2FNew%2FRows%2FLineCoordinates.lean#l201-dataweylnormsq_linepolycoords_le) · [Lean 源码 · 对偶测试及最终尺度估计](/?file=src%2FNew%2FRows%2FLineArithmetic.lean&view=source&end=73#L54)

[Lean 源码](/?file=src%2FNew%2FRows%2FLineArithmetic.lean&view=source&end=105#L30)
