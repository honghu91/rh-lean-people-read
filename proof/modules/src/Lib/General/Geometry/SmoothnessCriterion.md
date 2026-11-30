# 从切空间界与全纯浸入推出光滑

### L16 smooth_of_immersion

选取包含整条弧 $a$ 的仿射开 $W$。令 $B=\Gamma(X,W)$，结构映射与弧分别由 $R\to B$、$B\to V$ 给出，$B$ 在 $R$ 上有限型。经 $B\to V\to k$ 取闭点。相对余切空间 $k\otimes_B\Omega_{B/R}$ 由元素 $1\otimes db$ 生成。以其对偶为 $M$，用通用微分得到 $B\to k\oplus M^*$ 的平方零变形。它约化为闭点且在底环上恒定。若沿某个 $l$ 的求值后变形恒定，则 $l$ 在所有 $1\otimes db$ 上为零，故 $l=0$。题设的切空间界适用，因此余切空间维数至多 $d$。从这些微分选基并补成 $d$ 项，记对应元素为 $z_i$。

令 $A=R[Z_1,\ldots,Z_d]$，以 $Z_i\mapsto z_i$ 映入 $B$。自然满射 $k\otimes_B\Omega_{B/R}\to k\otimes_B\Omega_{B/A}$ 杀掉各 $dz_i$，故目标为零。由非分歧轨迹的余切支撑判据（unramifiedLocus_eq_compl_support），$B$ 在该点对 $A$ 非分歧。用 exists_hasStandardEtaleSurjectionOn 找到某 $B_f$，使之为标准平展 $A$-代数 $C$ 的商。$f$ 在闭点的值非零，因 $V\to k$ 局部，$f$ 在 $V$ 的像为单位，弧经过 $B_f$。$B_f$ 对 $A$ 形式非分歧，因为它是形式非分歧代数的商。

在全纯族上求各 $z_i$ 的值，得到在 $b$ 附近的复坐标映射。若某切向量使这些值的一阶微分全为零，则沿该向量的射流在 $A$ 上恒定，因族固定底环 $R$ 的值。射流仍在 $B_f$ 的开集中。把射流和其常值提升都视作从 $B_f$ 到复平方零环的映射，由形式非分歧性和相同的约化，它们相等。全纯浸入假设遂使该切向量为零。因此坐标映射在 $b$ 的导数单射，源靶等维而满射。若 $Q\in A$ 在 $V$ 中映为零，则 $Q(z)$ 在 $\phi(b)$ 为零，因邻近点是其特化，且在同一开集内，$Q(z)$ 也在这些点为零。由 eq_zero_of_submersion，复系数多项式在该坐标映射像上局部消失使它为零，再由 $R\hookrightarrow\mathbb C$ 得 $Q=0$。因此 $A$ 嵌入 $V$。

$A$ 是整闭整环。设标准平展 $C$ 的生成元在 $V$ 的像为 $y$，定义它的首一多项式为 $F$。最小多项式 $m_y$ 整除 $F$，写 $F=m_yG$（minpoly.isIntegrallyClosed_dvd）。因 $F'(y)$ 为单位，$G(y)$ 为单位。若 $c\in\ker(C\to B_f)$，乘以标准呈示中已倒置元素的某个幂后可写成某个 $P$ 在生成元的值。$P(y)=0$，故 $m_y\mid P$，从而 $F\mid GP$。所以再倒置 $G$ 的值后核消失，原满射成为同构。于是 $B_f$ 的该局部化是平展 $A$-代数，且因倒置元素在 $V$ 成单位，仍包含整条弧。多项式环在 $R$ 上标准光滑、相对维数 $d$，复合平展映射后仍光滑、相对维数 $d$。取该仿射局部化在 $X$ 中的开像即得 $U$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FSmoothnessCriterion.lean&view=source&end=89#L16)
