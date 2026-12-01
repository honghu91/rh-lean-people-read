# 全局范数根与 Weil 数据的扩张

### L21 exists_global_root

设 $\sigma$ 为扩张的非平凡 Galois 元，阶为素数 $p$。给定酉矩阵的特征多项式 $P$ 被 $\sigma$ 固定，且已有有限阿代尔多项式范数根 $z$。写 $k:E'\to\mathbb A_{E',f}$ 为嵌入。因矩阵可逆，$P$ 与 $X$ 互素，故取 Bézout 系数 $v$ 使 $vX\equiv1\bmod P$。若酉矩阵 $\gamma$ 被 $P$ 杀掉，则 $v(\gamma)=\gamma^{-1}=\gamma^\ast$。对多项式 $f$，变换 $\beta(f)=\bar f\circ v$（先把 $v$ 映到有限阿代尔）在 $\gamma$ 的值为 $f(\gamma)^\ast$。

令 $N$ 为 $z$ 的长度 $p$ 的扭范数，取 $T(f)=z\,\sigma(f)$，则 $T^p(1)=N$。对题设中具有特征多项式 $P$ 的有限阿代尔酉矩阵，IsNormRoot 的根商等式使 $X\beta(N)-N$ 的求值为零。特征多项式引理给出 $P$ 整除此差的某次幂。$\sigma$ 置换 $P$ 的首一不可约因子，记置换为 $\tau$。对每个因子 $q$，令 $L_q=E'[X]/(q)$、$\lambda_q$ 为 $X$ 的像。原矩阵在每个复嵌入下都是酉矩阵，故 $q$ 的根模都为 $1$。添根域的 CM 表示给出 CM 域 $L_q$ 和满射的有限阿代尔求值 $\theta_q$，其核由 $q$ 生成。因为 $\lambda_q\bar\lambda_q=1$ 且 $v(\lambda_q)=\lambda_q^{-1}$，有 $\theta_q\beta(f)=\overline{\theta_q f}$。 [矩阵多项式求值的特征多项式](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FValuedMatrix.lean#l31-charpoly_dvd_charpoly_aeval_comp) · [添根域的 CM 表示](/proof/notes?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangePlaces.lean#l37-adjoinroot_cm_presentation)

在 $L_q$ 的有限 adele 中代入 $\lambda_q$。此环约化，前述幂整除关系给出 $\theta_q(N)=\lambda_q\overline{\theta_q(N)}$。用 $\lambda_q$ 的乘法矩阵作为 IsNormRoot 行列式条件中的测试矩阵，它被 $P$ 杀掉。故 $\theta_q(z)$ 的范数是落在给定特征核内的 idèle，且乘法矩阵可逆推出 $\theta_q(z)$ 为单位。对相邻因子 $q,\tau q$，$\sigma$ 诱导 $L_q\to L_{\tau q}$ 的同构，送根到根。于是 $T$ 在各因子间由该同构后乘 $\theta_{\tau q}(z)$ 实现，保持单位。

因 $p$ 为素数，$\tau$ 的轨道长度是 $1$ 或 $p$。对长度 $1$ 的轨道，诱导的 $g$ 固定 $\lambda_q$，在 $E'$ 上限制为非平凡的 $\sigma$，而 $g^p$ 固定系数域和根，故 $g$ 的阶是 $p$。$T^p(1)$ 的这一分量是 $\theta_q(z)$ 的 $g$ 范数。借行列式条件和范数传递性，可应用范数自伴化引理，取得域中的单位 $y_q$ 和阿代尔单位 $c_q$，使 $\bar c_q\,y_q\,\theta_q(Tc)$ 自伴。这里 $c$ 可以通过 $\theta_q$ 的满射性任选提升。对长度 $p$ 的轨道，在代表处取 $c_q=1$，用主 idèle 自伴化引理选 $y_q$，使 $y_q\theta_q(T^p1)$ 自伴。 [由范数条件取得自伴乘积](/proof/notes?file=src%2FLib%2FGaloisRep%2FBaseChange%2FUnitaryRoots.lean#l27-isstepexists_selfadjoint_of_norm) · [用主 idèle 化为自伴](/proof/notes?file=src%2FLib%2FGaloisRep%2FBaseChange%2FUnitaryRoots.lean#l19-exists_star_principalidele_mul_eq)

沿每条轨道，从所选代表的 $c_q$ 开始，用 $T$ 传到后续因子，在非代表处取有理乘子为 $1$。在非回绕的一步，$\bar c_q\,y_q\,\theta_q(Tc)$ 成为同一个数的共轭乘自身。回到代表的一步正是上面的周期等式。所有因子中的 $y_q\,\theta_q(Tc)$ 都是单位。对有理乘子和 adele 的 $c_q$ 分别用互素因子的中国剩余定理，拼成有理多项式 $w$ 和 adele 多项式 $c$，令 $x=wT(c)$。于是每个 $\theta_q(x)$ 可逆，且 $\overline{\theta_q(c)}\,\theta_q(x)$ 自伴。

取任意被 $\operatorname{rad}P$ 杀掉的酉矩阵 $\gamma$。若两个多项式在所有 $\theta_q$ 上相等，则其差被各个两两互素的因子整除，进而被这些因子的乘积整除。这一乘积是根基的一个单位倍，故两个多项式在 $\gamma$ 上求值相同。再用中国剩余定理把各 $\theta_q(x)^{-1}$ 拼成多项式 $d$，得 $x(\gamma)d(\gamma)=I$，故 $x(\gamma)$ 可逆。各因子的自伴性给出 $c(\gamma)^\ast x(\gamma)=x(\gamma)^\ast c(\gamma)$，右乘逆得 $c(\gamma)^\ast=x(\gamma)^\ast(c d)(\gamma)$。若 $a x(\gamma)^\ast=x(\gamma)$，左乘 $a$ 得 $a c(\gamma)^\ast=(xcd)(\gamma)=c(\gamma)$，其中各多项式求值可交换。这就是 $c$ 的根商关系。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FWeilDataExtension.lean&view=source&end=94#L21)

### L102 nonempty_weilData_of_unramified

用 $E$ 的 Weil 数据中的 $j$ 在 $L$ 中的像。CM 型相容使各无限处的虚部仍为正。共轭与嵌入相容，故 $\bar j=-j$，且 $(1-j^{-1})/2$ 的整性随环映射传递。

在有限处取绝对不同理想的 idèle 生成元 $g$，令 $s=jg$。记 $A(u)=\log v(s_u)$，它等于 $j$ 的对数赋值减去绝对不同理想在 $u$ 的重数。在 $u$ 与 $\bar u$ 两处值相同，因为 $j$ 反自伴而不同理想共轭不变。若 $u=\bar u$，其下方的 $w$ 也固定。由 $E$ 上的自对偶性，$j$ 在 $w$ 的对数赋值等于绝对不同理想重数减去 $2\log v(\alpha_w)$。大域的对数赋值乘分歧指数，而相对不同在 $u$ 的重数由题设为零。因此 $A(u)$ 为偶数。取 idèle $\beta$，令它在 $u$ 的对数赋值为 $(\mathbf1_{u<\bar u}-A(u))/2$ 的整数商，所用序只需为线序。这些数仅有限个非零，故可用均匀化元的幂构造 $\beta$。若两处相异，只有一处的指示数为 $1$，两个整数商相加为 $-A(u)$。若两处相同，同一结论来自偶性。故 $j\beta\bar\beta$ 的对数赋值正是绝对不同重数，得到自对偶性。

将 $E$ 的分裂特征与 $L/E$ 的 idèle 范数复合。主 idèle 的范数仍主，因为无穷处分纤维的乘积是域范数在相应嵌入下的值，故新特征杀主 idèle。范数与共轭交换，故特征在共轭下仍取逆。有限整单位的范数仍为整单位，无穷处的归一化相位乘积按下方处所分组，得到所需单位公式。主 idèle 与范数分解定理的最后一项说明，这种分裂特征在共轭固定处的均匀化元上取值 $-1$。结合 $L$ 的稳定不分歧条件即得 Weil 数据。 [主 idèle 与范数分解](/proof/notes?file=src%2FLib%2FClassField%2FGlobal%2FCMNorms.lean#l35-exists_eq_principalidele_mul_norm) · [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FWeilDataExtension.lean&view=source&end=135#L102)
