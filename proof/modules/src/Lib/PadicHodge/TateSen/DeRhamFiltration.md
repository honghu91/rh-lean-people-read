# Fontaine 的 de Rham 滤过及其不变量

### L16 forall_smul_eq_iff_mem_localFieldOf

若 $x$ 被 $j(\Gamma)$ 固定，开像使 $x$ 被 $G_p$ 中单位元的某个邻域固定。`exists_algebraic_of_fixed_near_one` 给出 $a\in\overline{\mathbb Q}_p$ 在 $\mathbb C_p$ 中的像为 $x$。由代数闭包嵌入的单射性及等变性，$a$ 也由 $j(\Gamma)$ 固定，因此属于局部固定域。反过来，固定域元素在 $\mathbb C_p$ 中的像仍被每个 $j(g)$ 固定。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FTateSen%2FDeRhamFiltration.lean&view=source&end=19#L16)

### L23 prime_tPeriod

$\xi$ 为素元，而 $t$ 与 $\xi$ 相伴。相伴关系传递素性，故 $t$ 为素元。 [ξ 在 de Rham 正周期环中为素元](/proof/notes?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdRPlus.lean#l133-bdrplusprime_xi) · [t 与 ξ 相伴](/proof/notes?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdR.lean#l185-bdrplusassociated_xi_tperiod) · [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FTateSen%2FDeRhamFiltration.lean&view=source#L23)

### L27 tUnit

$t$ 为素元故非零，其在分式域中的像仍非零。在域中非零元素可逆，取对应的单位。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FTateSen%2FDeRhamFiltration.lean&view=source#L27)

### L31 hodgeFil

在 $B_{\mathrm{dR}}$ 中取由 $(t^\times)^n$ 生成的 $B_{\mathrm{dR}}^+$ 子模，其中 $t^\times$ 表示 $t$ 在分式域中的单位。这样对负整数 $n$ 也可取幂。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FTateSen%2FDeRhamFiltration.lean&view=source#L31)

### L35 mem_hodgeFil

在单生成子模中等价于为生成元的一个 $B_{\mathrm{dR}}^+$ 标量倍。把标量作用写成乘法，就得到存在 $y$ 使 $y t^n=x$ 的条件。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FTateSen%2FDeRhamFiltration.lean&view=source#L35)

### L37 algebraMap_mem_hodgeFil_zero

$t^0=1$，故可取 $y$ 本身作 L35 中的系数。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FTateSen%2FDeRhamFiltration.lean&view=source#L37)

### L39 hodgeFil_anti

由 $t^{n+1}=t\,t^n$ 且 $t\in B_{\mathrm{dR}}^+$，下一层的生成元已在第 $n$ 层中。沿整数反复用一步包含，得到整个滤过反单调，见 `antitone_int_of_succ_le`。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FTateSen%2FDeRhamFiltration.lean&view=source#L39)

### L41 mul_mem_hodgeFil

把 $x,y$ 写成 $a t^m,b t^n$，其中 $a,b$ 在 $B_{\mathrm{dR}}^+$。乘积是 $(ab)t^{m+n}$，故属于第 $m+n$ 层。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FTateSen%2FDeRhamFiltration.lean&view=source&end=42#L41)

### L44 algebraMap_mem_hodgeFil_iff_xi_pow_dvd

由 L35，$y$ 的像在第 $M$ 层等价于在 $B_{\mathrm{dR}}^+$ 中 $t^M\mid y$，用分式域嵌入的单射性把等式拉回环中。$t$ 和 $\xi$ 相伴，故其 $M$ 次幂相伴，可将整除因子替换为 $\xi^M$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FTateSen%2FDeRhamFiltration.lean&view=source&end=46#L44)

### L48 algebraMap_mem_hodgeFil_one_iff

由 L44 取 $M=1$，再用 `thetaBdR_eq_zero_iff` 将被 $\xi$ 整除改写为 Fontaine 映射下的像为零。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FTateSen%2FDeRhamFiltration.lean&view=source&end=49#L48)

### L51 qpBar_mem_hodgeFil_iff

若 $n>0$，第 $n$ 层包含在第一层内。由 L48，$\theta_{\mathrm{dR}}$ 将 $x$ 的像送到零。它在 $\overline{\mathbb Q}_p$ 上是到 $\mathbb C_p$ 的嵌入，所以 $x=0$。反向若 $n\le0$，L37 和反单调性把代数数的像送入第 $n$ 层。若 $n>0$，假设强制 $x=0$，它属于每一层。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FTateSen%2FDeRhamFiltration.lean&view=source&end=53#L51)

### L55 smul_tUnit_zpow

$t$ 的定义给出 $g(t)=\chi_p(g)t$。对非负整数次幂用环作用保持乘法，对负整数次幂再用保持取逆，得到 $g(t^k)=\chi_p(g)^k t^k$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FTateSen%2FDeRhamFiltration.lean&view=source&end=56#L55)

### L60 BdR.exists_sub_mem_of_smul_sub_mem

设 $j:\Gamma\to G_p$ 的像开，$S$ 是 $B_{\mathrm{dR}}^+$ 子模，且对每个 $g$ 有 $j(g)x-x\in S$。反设对所有 $a\in K=\operatorname{localFieldOf}(\Gamma)$ 都有 $x-a\notin S$。特别地 $x-a\ne0$，故离散赋值环的分式域分解给出 $x-a=u t^n$，其中 $u$ 是 $B_{\mathrm{dR}}^+$ 的单位，$n\in\mathbb Z$。由于 $a$ 固定，L55 和假设给出
$$
(\chi_p(j(g))^n j(g)(u)-u)t^n\in S
$$
对每个 $g$ 成立。括号中的系数如果是单位，就能先乘其逆再乘 $u$，推出 $x-a\in S$。因此每个系数都在极大理想中。应用 $\theta_{\mathrm{dR}}$，得非零残值 $\bar u$ 满足 $\chi_p(j(g))^n j(g)(\bar u)=\bar u$。

因为像开，此等式在 $G_p$ 的某个单位元邻域成立。若 $n\ne0$，Tate 的非平凡扭转不变量消失定理迫使 $\bar u=0$，矛盾。因此每个这样的分解都有 $n=0$，而 L16 说明 $\bar u$ 来自 $K$。先对 $a=0$ 用此结论，得到 $x=u$ 且有 $a_0\in K$ 满足 $\theta_{\mathrm{dR}}(u)=a_0$，故 $x-a_0$ 在极大理想中。再对 $a=a_0$ 用同一结论，却得到 $x-a_0$ 是单位，矛盾。 [Tate 的非平凡扭转不变量消失定理](/proof/notes?file=src%2FLib%2FPadicHodge%2FTateSen%2FNearOne.lean#l57-tate_eq_zero_of_chi_twist) · [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FTateSen%2FDeRhamFiltration.lean&view=source&end=71#L60)
