# Eichler 变换与标架的主子式

### L19 eichlerMap

设 $h(v,w)=v^*Jw$，$x,u$ 为两个向量，$\varsigma$ 为标量。Eichler 矩阵定义为 $I+xu^*J-(u+\varsigma x)x^*J$，由单位矩阵和两个秩至多一的修正组成。 [Lean 源码 · 两个外积构成矩阵](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FEichlerMaps.lean&view=source&end=19#L18)

### L26 eichlerMap_mulVec

作用在 $v$ 上时，外积 $xu^*J$ 给 $h(u,v)x$，另一项给 $h(x,v)(u+\varsigma x)$，所以

$$
E(v)=v+h(u,v)x-h(x,v)(u+\varsigma x).
$$

[Lean 源码 · 外积和向量相乘](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FEichlerMaps.lean&view=source&end=27#L26)

### L29 exists_unitary_eq_eichlerMap

设 $J$ 为 Hermitian 矩阵，$h(x,x)=h(u,x)=0$，且 $\varsigma+\bar\varsigma=h(u,u)$。记 $a(v)=h(u,v)$、$b(v)=h(x,v)$。把 $E(v)=v+(a(v)-\varsigma b(v))x-b(v)u$ 代入 $h(Ev,Ew)$。一次项中的 $a(v),a(w)$ 相消，剩下 $-(\varsigma+\bar\varsigma)\overline{b(v)}b(w)$。两份修正项之间的配对只留下 $h(u,u)\overline{b(v)}b(w)$。两者相消，故 $E$ 保持 $h$。 [Lean 源码 · 展开等距条件并用 Hermitian 对称性](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FEichlerMaps.lean&view=source&end=32#L29)

又有 $b(Ev)=b(v)$、$a(Ev)=a(v)-h(u,u)b(v)$。将这两个式子代入以 $-u,\bar\varsigma$ 构造的 Eichler 变换，合成得到 $v+(h(u,u)-\varsigma-\bar\varsigma)b(v)x=v$。交换两组参数给另一方向同样的合成，因此逆矩阵存在，$E$ 是酉群中的元素。 [Lean 源码 · 以相反向量和共轭标量构造逆](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FEichlerMaps.lean&view=source&end=32#L30)

### L34 Filling.leadingMinor_frameGram_besselU_mul

令 $Z=T.\operatorname{frameGram}(\gamma)$。左右乘入 $u^{-1},u'$ 后，新标架矩阵为 $A(u)^*ZA(u')$，其中 $A(u),A(u')$ 是标架上的上单位三角矩阵。它们的前 $l$ 列只在前 $l$ 行有支撑。因此乘积的前 $l$ 阶主块等于三个前 $l$ 阶主块的乘积。两侧的三角块及其共轭转置的行列式都为 $1$，故该主子式保持。 [标架双侧平移的公式](/proof/notes?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean#l187-framegram_inv_mul_mul) · [Lean 源码 · 限制到主块并取行列式](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FEichlerMaps.lean&view=source&end=42#L34)

### L44 Filling.frameGram_eq_frameImage

把原标架列记为 $F$，把其经 $\gamma$ 变换后的列记为 $\gamma F$。矩阵 $F^*J(\gamma F)$ 的 $(i,j)$ 项就是 $h(f_i,\gamma f_j)$，逐项等于定义的标架 Gram 矩阵。 [Lean 源码 · 展开矩阵的每个条目](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FEichlerMaps.lean&view=source&end=45#L44)

### L47 Filling.frameGram_inv

对等距变换 $\gamma$ 使用 $h(f_i,\gamma^{-1}f_j)=h(\gamma f_i,f_j)=\overline{h(f_j,\gamma f_i)}$，故逆元的标架矩阵为原矩阵的共轭转置。 [Lean 源码 · 等距性与 Hermitian 对称性](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FEichlerMaps.lean&view=source&end=48#L47)

### L51 exists_mulVec_eq_single_det

取 $y$ 为 $\operatorname{adj}(Z)$ 的最后一列。由 $Z\operatorname{adj}(Z)=\det(Z)I$，$Zy$ 是最后一个坐标上取值 $\det Z$ 的向量。$y$ 的最后一项是末对角余子式，符号为正，恰等于删去最后行列后的主子式。 [Lean 源码 · 伴随矩阵的末列及余子式](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FEichlerMaps.lean&view=source&end=53#L50)
