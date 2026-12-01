# 周期矩阵的 Breuil–Kisin 标架

### L25 Lift.Chart.exists_det_ne_zero

在满足 $R(\det N)\ne0$ 的矩阵中，按已属于 $X$ 的行的指标集取极大者。单位矩阵给出起点，指标有限。若第 $k$ 行不在 $X$，任取 $x\in X$ 替换该行。其他已有的行保留，并新增第 $k$ 行，故由极大性，替换后行列式的 $R$ 像必为零。按第 $k$ 行展开（cramer_eq_adjugate_mulVec），这就是说每个 $x\in X$ 与 $\operatorname{adj}(N)$ 的第 $k$ 列点积后经 $R$ 为零。由分离假设，该列各项经 $R$ 为零。再按第 $k$ 行展开原行列式，得到 $R(\det N)=0$，矛盾。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FPeriodMatrixFrame.lean&view=source&end=31#L25)

### L40 exists_fixed_ker

由 exists_mulVec_eq_zero_iff 取非零核向量 $w$，令其支撑按包含关系极小。赋值环的主理想全序，故在有限个坐标中可选 $t=w_\nu$ 整除所有坐标。写 $w=ta$。因 $w\ne0$，$t\ne0$，约去 $t$ 得 $a_\nu=1$ 和 $Ma=0$。若环自同态 $g$ 满足 $M(g\circ a)=0$，则 $g\circ a-a$ 仍在核中。其支撑包含于 $w$ 的支撑，因为 $t\ne0$ 且 $g(0)=0$，在 $\nu$ 处则为 $g(1)-1=0$。若差非零，便违背极小性，所以 $g\circ a=a$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FPeriodMatrixFrame.lean&view=source&end=46#L40)

### L53 Lift.Chart.IsPeriodMatrix.exists_frame

记 $S=c.S$，$S_B=c.\mathrm{bicommutant}$，$\pi$ 为 Witt 向量的常数系数。由 exists_basis 取 $\det Q\ne0$、$Z$ 在 $S_B$ 上且 $UZ=E^hQ$，其中写入周期环的系数已取自然像。同一引理给出两条性质：若 $Uy=E^hx$ 且 $y$ 在 $S_B$ 上，则 $x\in QS^d$。对任意 $B^+$ 上的解，若 $p\nmid\delta$ 且行向量 $\ell Q$ 的各项被 $\delta$ 整除，则 $\delta\mid\ell x$。 [周期矩阵的基与整除性质](/proof/notes?file=src%2FLib%2FPadicHodge%2FWachKisin%2FPeriodMatrixBasis.lean#l81-liftchartisperiodmatrixexists_basis)

对 $UZ=E^hQ$ 施以 Frobenius 或 Galois 作用，并代入 $\rho\,m(U)=UF$、$w\,m(E)=Er$，得到 $U w^hF m(Z)=E^h r^h \rho m(Q)$。在 Frobenius 情形取 $\rho=v^{-1}I$、$w=E/\varphi(E)$、$r=1$。左侧的解矩阵在 $S_B$ 上，因为 $F,Z$ 在其中且 $\varphi(E)$ 在其中可逆，故逐列得到 $QB=v^{-1}\varphi(Q)$，$B$ 在 $S$ 上。若 $\pi(\det B)=0$，由行列式等式、$v$ 可逆及 $\varphi$ 为保 $p$ 的自同构，归纳得到 $p^n\mid\det Q$ 对所有 $n$ 成立。$p$ 进分离性与 $\det Q\ne0$ 矛盾。对于满足 FixesThetaZ 的 $g$，同一作用公式给出 $Ug(Z)=E^h\rho_g g(Q)$，其中 $\rho_g$ 已吸收 $g(E)/E$ 的 $h$ 次幂。若 $g$ 逐点固定 $S$，则它是保 $A_{\max}$ 像的 $S$ 线性映射，与乘 $Z$ 各项的映射交换。在 $1$ 处求值可知 $g(Z)=Z$。此时 $g$ 也满足 FixesThetaZ，消去 $E^h$ 得 $Q=\rho_g g(Q)$。

先验证模 $p$ 饱和性。若 $Qt=pw$，$t\in S^d$，则因 $p$ 在 $S_B$ 内可逆，$Zt/p$ 在 $S_B^d$ 中并满足 $U(Zt/p)=E^hw$。由基的性质得 $w=Qt'$，$t'\in S^d$。由 $\det Q\ne0$ 得 $t=pt'$。取 $Q$ 各行的所有 $(p,z)$ 进拓扑基的 $S$ 线性坐标作为行向量族。若 $t$ 与这些行的点积经 $\pi$ 全为零，则由 adicBasis.mem_of_coord，$Qt$ 的每一项约化后都属于 $(\pi(z))^n$，对所有 $n$ 成立。由倾斜环的 $(\pi(z))$ 进分离性和已证的饱和性，$\pi(t)$ 为零。于是 exists_det_ne_zero 给出由这些行组成的矩阵 $N$，使 $\pi(\det N)\ne0$。 [双交换子中的逆元](/proof/notes?file=src%2FLib%2FPadicHodge%2FWachKisin%2FChartScalars.lean#l172-liftchartexists_bicommutant_mul_p_eq_one) · [从分离向量族选取行列式非零的行](/proof/notes?file=src%2FLib%2FPadicHodge%2FWachKisin%2FPeriodMatrixFrame.lean#l25-liftchartexists_det_ne_zero)

若 $p\mid\det Q$，由 exists_fixed_ker 给 $\pi(Q)$ 选核向量 $a$，使 $a_\nu=1$。当 $g$ 固定 $S$ 时，上述 $Q=\rho_g g(Q)$ 使 $g(a)$ 仍在核中，故 $g(a)=a$。设 $K=\pi(\det B)\pi(\det N)\ne0$。对任意完美化分量 $M$，由 eventually_exists_coeff_eq_of_fixed 和坐标的有限性，取同一个 $n$ 及 $s_i\in S$，使 $a_i$ 的第 $M$ 分量等于 $\pi(s_i)$ 的第 $M+n$ 分量。Frobenius 关系从 $C_0=I$ 递推 $C_{n+1}=B\varphi(C_n)$，给出 [归一化的核向量](/proof/notes?file=src%2FLib%2FPadicHodge%2FWachKisin%2FPeriodMatrixFrame.lean#l40-exists_fixed_ker) · [逼近固定元素的分量](/proof/notes?file=src%2FLib%2FPadicHodge%2FWachKisin%2FChartScalars.lean#l59-liftcharteventually_exists_coeff_eq_of_fixed)
\[
 \pi(Q)\pi(C_n)a^{p^n}=0,\qquad K\pi(\det C_n)\mid K^{p^n}.
\]
第一式由 Frobenius 将核送入变换后的核得到。第二式由前一步的整除关系取 $p$ 次幂，再用 $K\pi(\det B)\mid K^2\mid K^p$ 和 $\pi(\det C_{n+1})=\pi(\det B)\pi(\det C_n)^p$ 得出。记 $\psi=\operatorname{coeff}_{M+n}\circ\pi$。核关系和分量逼近使 $QC_ns$ 各项在该分量下为零。用 mk_thetaPhiInv_eq_coeff 把它写成 $\theta\varphi^{-(M+n)}$ 后被 $p$ 整除，再由 exists_frobE_dvd_sub_of_dvd 传给构成 $N$ 的 $S$ 线性坐标，得到 $\psi(NC_n)\psi(s)=0$。因 $\psi(s_\nu)=1$，伴随矩阵给出 $\psi(\det(NC_n))=0$。对整除关系取第 $M+n$ 分量，得 $K^{p^n}$ 在该分量为零，即 $K$ 的第 $M$ 分量为零。对所有 $M$ 如此，与 $K\ne0$ 矛盾。

现在对任意 $UY=E^hX$，用 $\delta=\det Q$ 对 $Y$ 的列和 $\operatorname{adj}(Q)$ 的行应用 exists_basis 的整除性质。得 $\operatorname{adj}(Q)X=(\det Q)D$，左乘 $Q$ 并消去 $\det Q$ 即 $X=QD$。对 $UU'=(E\tau)^hI$ 应用此结论，得到 $QL=\tau^hI$。再由 exists_Ainf_approx 逐项逼近 $U$ 并统一 $p$ 的指数为 $n$。写 $\mu=E\tau t$，则逼近矩阵 $X$ 在 $A_{\inf}$ 上，且在 $B^+$ 中有 $X=p^n U(I-t^hU'W)$，$W$ 为误差项矩阵。故 $E^hX$ 是 $U$ 的右倍，从而 $X=QD$。除以 $p^n$，并用 $QL=\tau^hI$ 改写误差项，得到
\[
 U=Q\bigl(p^{-n}D+(tE)^h LW\bigr).
\]
取括号内为 $Z'$，由 $QZ'Z=E^hQ$ 和 $\det Q\ne0$ 得 $Z'Z=E^hI$。最后，对 $Ug(Z)=E^h\rho_g g(Q)$ 再用 \(UY=E^hX\) 的结论，写 $\rho_g g(Q)=QG$，于是 $Ug(Z)=UZG$。由 hU.mulVec_injective 逐列消去 $U$，得 $g(Z)=ZG$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FPeriodMatrixFrame.lean&view=source&end=128#L53)
