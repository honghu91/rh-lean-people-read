# 用 Theta 坐标延拓截面和同态

### L29 exists_section_of_hasThetaCoords

设 $s'$ 可加且在周期格上为零，投影满足 $\pi(s'(z))=u(z)$。这里 $\nu=[n]$、$m=n^2$，$n$ 在 $O$ 中可逆。对偶格乘 $n$ 落在周期格内，且对应的平移保持 $N$ 的类。由加法性 $s'(nz)=\nu(s'(z))$。假设 $\nu^*\pi^*N\otimes M^m$ 与 $\nu^*M\otimes\pi^*(N^m)$ 的 Picard 类相同，由 `picClass_eq_iff` 取比较标架 $w$。取 $s'$ 的泛纤维复点族的约化闭包 $p:\Gamma\hookrightarrow A'$，记对应稠密复点为 $P(z)$。因 $A'$ 在底上固有且 $A$ 在底上分离，$\pi$ 固有，故 $\pi p$ 固有，且其像含 $u$ 的稠密泛纤维点族，由 `IsDenseFamily.surjective` 满射。 [Picard 类相等的标架判据](/proof/notes?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean#l105-linebundlepicclass_eq_iff)

源线束 $N$ 的 theta 型为正，给出射影嵌入的 $M$ 有同型坐标 $f_j$，且至少一个 $f_j(0)\ne0$。由 `exists_sections_of_translation_stable`，取共同非零倍数 $\gamma$ 和 $N$ 的全局截面 $r_j$。它们在 $u(z)$ 的 $i$ 图中取值 $\gamma f_j(z)/\theta_i(z)$（当分母非零），并且在任意域值点的对偶格平移轨道上不会全部消失。把两束沿 $s'$ 的 theta 坐标代入 `riemannForm_eq_of_isFrame`，$w$ 在复点上等于一个常数乘两组坐标的比。按选定的图，该比由分子 $f(nz)\theta(z)^m$ 与分母 $\theta(nz)f(z)^m$ 的相应坐标组成。 [平移稳定性给出全局截面](/proof/notes?file=src%2FLib%2FShimura%2FThetaGroup%2FComplexComparison.lean#l69-exists_sections_of_translation_stable) · [由比较标架得到 theta 坐标比](/proof/notes?file=src%2FLib%2FShimura%2FUniformisation%2FThetaCoords.lean#l134-hasthetacoordsriemannform_eq_of_isframe)

现在证明 $r_j$ 在 $\Gamma$ 中任一域值点投影到 $A$ 后没有共同零点。设在图 $i$ 处全为零。由轨道结论，存在 $z_0$ 在对偶格中，使某个 $r_j$ 在平移后的图 $a$ 不消失。令 $T$ 为 $A'$ 上按 $s'(z_0)$ 平移。因 $nz_0$ 在格中，$\nu T=\nu$。同时 $T$ 在复点上把 $s'(z)$ 移到 $s'(z+z_0)$，并与 $\pi$ 后按 $u(z_0)$ 平移相容。

记 $Q=M\otimes\pi^*N$，取原点的 $Q$ 图 $(b,i)$、经 $T$ 的 $Q$ 图 $(b_1,a)$ 及经 $\nu$ 的 $Q$ 图 $(b',i')$。写 $\varphi_{b,i,j}$ 为在这些相应图中 $w$ 的取值乘 $(r_{j,i}\circ\pi)^m$。在三图共同定义的开集上，两边
$$
\varphi_{b,i,b}\,(g^M_{b_1j}\circ T)^m
\quad\text{与}\quad
\varphi_{b_1,a,j}\circ T
$$
都是正则函数。沿 $P(z)$ 比较时，先代入上面的 $w$ 公式及 $r_j$ 的取值，再用 theta 变换律和 $nz_0$ 在格中。具体地，$\varphi_{b,i,j}$ 化为 $C\gamma^m(f_{b'}(nz)/\theta_{i'}(nz))(f_j(z)/f_b(z))^m$。左边在 $\varphi_{b,i,b}$ 中最后的比值为 $1$，其余坐标的比来自 $g^M_{b_1j}$ 在 $T$ 后的取值。右边的相同比值来自 $\varphi_{b_1,a,j}$ 中的最后一项。剩下的 $f_{b'}/\theta_{i'}$ 是同型 theta 函数的比，格平移不改变它，而 $n(z+z_0)-nz$ 在格中，故两边相等。故由 `IsSeparatingFamily.pointFn_ext`，等式在给定的域值点也成立。左边含原处 $r_b$ 的正次幂，等于零。右边是一个单位乘平移后 $r_j$ 的 $m$ 次幂，且 $m=n^2\ne0$，矛盾。

用满射 $\Gamma\to A$ 与 `exists_picClass_eq_pull_hyperplane`，截面 $r_j$ 给出 $A$ 到射影空间的态射，其超平面束的拉回类为 $[N]$。在泛纤维族 $u(z)$ 上，坐标正比于 $f(z)$，与 $s'(z)$ 的 $M$ 坐标相同。由 `IsSeparatingFamily.exists_map_of_coords` 得 $e:A\to A'$ 和 $[e^*M]=[N]$。泛纤维限制的单射性使 $eu(z)=s'(z)$ 在整数环上也成立。$\pi e$ 与恒等在稠密复点族上相同，由分离外延性得 $\pi e=1$。 [无共同零点的截面给出超平面束的拉回](/proof/notes?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean#l272-linebundleexists_picclass_eq_pull_hyperplane) · [由分离点族上的射影坐标构造态射](/proof/notes?file=src%2FLib%2FGeneral%2FGeometry%2FSeparatingPoints.lean#l79-isseparatingfamilyexists_map_of_coords) · [Lean 源码](/?file=src%2FLib%2FShimura%2FExtension%2FArcExtension.lean&view=source&end=61#L29)

### L71 exists_hom_of_hasThetaCoords

取正整数 $k$ 使 $d=\mu+k$ 在 $O$ 中是单位。若连续两个候选都在极大理想中，它们的差 $1$ 也在其中，矛盾。对投影 $\pi:A\times A'\to A$ 应用 L29，截面族用 $z\mapsto(u(z),s'(z))$，在原格上为零。用 $N^d$ 作源束，用 $Q=\mathrm{pr}_2^*M\otimes\mathrm{pr}_1^*N^k$ 作目标束。基变换和张量的射影嵌入性质使 $Q$ 是嵌入。两束的 theta 型同为 $(dB,\chi^d)$，因为坐标相乘时两型相加，分别是 $\mu$ 与 $k$ 的倍数。

对 $dB$ 的对偶格中 $a$，$da$ 在 $B$ 的对偶格中。所以 $dn\,a$ 在原格中，$dn$ 又是单位。$N$ 按 $u(da)$ 的平移拥有提升。由 `exists_isTranslationLift_iff` 与平行四边形律的配对公式，这等价于 $N^d$ 按 $u(a)$ 的平移拥有提升。对两因子分别使用 `pull_nsmul_eq_sq_smul`，说明乘 $dn$ 拉回 $[N^d]$ 和 $[Q]$ 都等于乘 $(dn)^2$，由此得到 L29 所需的两束类等式。

于是得投影的截面 $e$，取 $\psi=\mathrm{pr}_2e$。由于 $\pi e=1$，$e$ 拉回 $[Q]$ 的等式为 $\psi^*[M]+k[N]=d[N]$，消去 $k[N]$。$e$ 在给定族上的等式给 $\psi(u(z))=s'(z)$。对 $A\times A$ 上检验加性的两态射，沿 $(u(z),u(w))$ 的稠密泛纤维点族，用 $s'$ 可加得到相等，再用分离外延性和 `isAdditive_of_universal` 得 $\psi$ 可加。 [Lean 源码](/?file=src%2FLib%2FShimura%2FExtension%2FArcExtension.lean&view=source&end=88#L71)
