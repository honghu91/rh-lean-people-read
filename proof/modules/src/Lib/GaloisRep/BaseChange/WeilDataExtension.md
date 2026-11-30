# 全局范数根与 Weil 数据的扩张

### L21 exists_global_root

写 $P$ 为给定酉矩阵的特征多项式，$k:E'\to\mathbb A_{E',f}$ 为嵌入。因该矩阵可逆，$P$ 与 $X$ 互素。取 Bézout 系数 $v$ 使 $vX\equiv1\bmod P$。因此若酉矩阵 $\gamma$ 被 $P$ 杀掉，$v(\gamma)=\gamma^{-1}=\gamma^\ast$。对多项式 $f$，变换 $\beta(f)=\bar f\circ v$（$v$ 先映入有限 adele）在 $\gamma$ 处的值就是 $f(\gamma)^\ast$。

令 $N$ 为 $z$ 的长度 $p$ 之扭范数，$T(f)=z\,\sigma(f)$，则 $T^p(1)=N$。由 IsNormRoot 的根商关系，$X\beta(N)-N$ 在给定的特征多项式为 $P$ 的 adele 矩阵上求值为零。由 charpoly_dvd_charpoly_aeval_comp，$P$ 整除这个差的某次幂。$P$ 的首一不可约因子 $q$ 由 $\sigma$ 置换，记此置换为 $\tau$。对每个 $q$，令 $L_q=E'[X]/(q)$、$\lambda_q$ 为 $X$ 的像。由原矩阵的酉性，在每个复嵌入下 $q$ 的根模长为 $1$，故 adjoinRoot_cm_presentation 给出 CM 域 $L_q$ 及满射的有限 adele 求值 $\theta_q$，核为 $(q)$ 的扩张。$\lambda_q\bar\lambda_q=1$，且 $v(\lambda_q)=\lambda_q^{-1}$，所以 $\theta_q\beta(f)=\overline{\theta_q f}$。

在 $L_q$ 的有限 adele 中代入 $\lambda_q$。此环约化，前述幂整除关系给出 $\theta_q(N)=\lambda_q\overline{\theta_q(N)}$。用 $\lambda_q$ 的乘法矩阵作为 IsNormRoot 行列式条件中的测试矩阵，它被 $P$ 杀掉。故 $\theta_q(z)$ 的范数是落在给定特征核内的 idèle，且乘法矩阵可逆推出 $\theta_q(z)$ 为单位。对相邻因子 $q,\tau q$，$\sigma$ 诱导 $L_q\to L_{\tau q}$ 的同构，送根到根。于是 $T$ 在各因子间由该同构后乘 $\theta_{\tau q}(z)$ 实现，保持单位。

因 $p$ 为素数，$\tau$ 的轨道长度是 $1$ 或 $p$。在长度 $1$ 的轨道，诱导的 $g$ 固定 $\lambda_q$ 且阶为 $p$，因为它在 $E'$ 上限制为非平凡的 $\sigma$，而 $g^p$ 固定系数和根。$T^p(1)$ 的该分量是 $\theta_q(z)$ 的 $g$-范数。前述行列式条件与范数传递性使 $\theta_q(z)$ 满足 IsStep.exists_selfAdjoint_of_norm 的特征核假设。由该引理，在这个因子上取有理单位 $y_q$ 及 adele 单位 $c_q$，使 $\bar c_q\,y_q\,\theta_q(Tc)$ 自伴，其中 $c$ 可由 $\theta_q$ 的满射任选提升。在长度 $p$ 的轨道取代表处 $c_q=1$，用 exists_star_principalIdele_mul_eq 将 $\theta_q(T^p1)$ 乘以有理单位 $y_q$ 后化为自伴。

沿每条轨道，从所选代表的 $c_q$ 开始，用 $T$ 传到后续因子，在非代表处取有理乘子为 $1$。在非回绕的一步，$\bar c_q\,y_q\,\theta_q(Tc)$ 成为同一个数的共轭乘自身。回到代表的一步正是上面的周期等式。所有因子中的 $y_q\,\theta_q(Tc)$ 都是单位。对有理乘子和 adele 的 $c_q$ 分别用互素因子的中国剩余定理，拼成有理多项式 $w$ 和 adele 多项式 $c$，令 $x=wT(c)$。于是每个 $\theta_q(x)$ 可逆，且 $\overline{\theta_q(c)}\,\theta_q(x)$ 自伴。

最后取任意被 $\operatorname{rad}P$ 杀掉的酉矩阵 $\gamma$。凡所有 $\theta_q$ 上相等的多项式，在 $\gamma$ 上求值相等，因为各扩张因子两两互素，其乘积是根基的单位倍。再用中国剩余定理拼出各 $\theta_q(x)^{-1}$ 的多项式 $d$，即得 $x(\gamma)d(\gamma)=I$，故 $x(\gamma)$ 可逆。由各因子的自伴性并拼回 $\gamma$，有 $c(\gamma)^\ast=x(\gamma)^\ast(c d)(\gamma)$。若 $a x(\gamma)^\ast=x(\gamma)$，则左乘 $a$ 后右侧为 $(xcd)(\gamma)=c(\gamma)$，这正是 $c$ 的根商条件。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FWeilDataExtension.lean&view=source&end=94#L21)

### L102 nonempty_weilData_of_unramified

用 $E$ 的 Weil 数据中的 $j$ 在 $L$ 中的像。CM 型相容使各无限处的虚部仍为正。共轭与嵌入相容，故 $\bar j=-j$，且 $(1-j^{-1})/2$ 的整性随环映射传递。

在有限处取绝对不同理想的 idèle 生成元 $g$，令 $s=jg$。记 $A(u)=\log v(s_u)$，它等于 $j$ 的对数赋值减去绝对不同理想在 $u$ 的重数。在 $u$ 与 $\bar u$ 两处值相同，因为 $j$ 反自伴而不同理想共轭不变。若 $u=\bar u$，其下方的 $w$ 也固定。由 $E$ 上的自对偶性，$j$ 在 $w$ 的对数赋值等于绝对不同理想重数减去 $2\log v(\alpha_w)$。大域的对数赋值乘分歧指数，而相对不同在 $u$ 的重数由题设为零。因此 $A(u)$ 为偶数。取 idèle $\beta$，令它在 $u$ 的对数赋值为 $(\mathbf1_{u<\bar u}-A(u))/2$ 的整数商，所用序只需为线序。这些数仅有限个非零，故可用均匀化元的幂构造 $\beta$。若两处相异，只有一处的指示数为 $1$，两个整数商相加为 $-A(u)$。若两处相同，同一结论来自偶性。故 $j\beta\bar\beta$ 的对数赋值正是绝对不同重数，得到自对偶性。

将 $E$ 的分裂特征与 $L/E$ 的 idèle 范数复合。主 idèle 的范数仍主，因为无限处的纤维乘积是域范数在相应嵌入下的值，故新特征杀掉主 idèle。范数与共轭交换，维持共轭取逆性质。有限整单位的范数仍为整单位，而无限处归一化的相位乘积按下面的处所分组，给出所需单位公式。由 exists_eq_principalIdele_mul_norm 的最后一项，任何这样的分裂特征在共轭固定处的均匀化元取值为 $-1$。连同 $L$ 的稳定不分歧假设，所构造数据满足 WeilData。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FWeilDataExtension.lean&view=source&end=135#L102)
