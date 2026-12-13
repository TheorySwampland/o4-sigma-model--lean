# 半轴方程与投影的补证

这是供稿件复核的数学推导。下列证明稿的 Lean 核验范围随 [STATE](STATE.md) 更新。未验收的文件不构成机器证明。

## 两个尺度覆盖相切圆盘

原稿 [Angular gluing and summability](../input/manuscript/work/borel-structure.md#angular-gluing-and-summability) 的换射线论证可作两种处理。

* 直接换射线时，在正实部的两条固定射线 $\rho,\sigma$ 之间有 $|\rho x+\sigma y|\ge c(x+y)$，其中 $c=\min(\operatorname{Re}\rho,\operatorname{Re}\sigma)>0$。乘子有界，取绝对值后用半轴正 Carleman 算子即得跨射线的 $L^2$ 界。仅有 $O(x^{-1/2})$ 的点态控制足以消去小弧，但它的平方在原点不可积。
* [Angle](../output/O4/Borel/Angle.lean) 采用固定射线和解析唯一性。取 $0<d<\pi/2$，令 $c=\cos d$、$t=\sin d$、$a=\min(c,t)/2$、$\eta=a/2$，再取 $z_\pm=e^{-id}(\pm a+i)$。则 $\operatorname{Re}z_\pm=t\pm ac>0$，$\operatorname{Im}z_\pm=c\mp at>\eta$。写 $e^{-id}u=x+iy$。相切圆盘 $\operatorname{Re}(e^{id}/u)>1/R$ 上有 $x>0$ 且 $|u|<R$，所以
    $$
    \max_\pm \operatorname{Im}(uz_\pm)=x+a|y|\ge a|u|>\eta|u|.
    $$
    每一角域 $|u|<r_\pm$、$\operatorname{Im}(uz_\pm)>\eta|u|$ 都开且凸。选 $R=\min(r_+,r_-)$。两域的交含整个短正实段。若两种真实方程解在该段给出同一条目，则复解析唯一性使它们在交集上一致。一致 Gevrey 估计分别取两组常数的较大值即可。此法无需把扇形估计统一到 $d=0$，也无需假定在整个复交集上的换射线等式。

[Matching](../output/O4/Sector/Matching.lean) 在短正实段取 $\rho=vz$。原始耦合使 $e^{-zx}4^{\rho x}=e^{-2B\rho x}$。用两种乘积次序的逆算子恒等式把加权方程的输出还原到轮廓条目。余下的同段一致性来自下文同一组实频数据。原稿对形式系数的逐阶方程仍全部保留，不能从实轴初段相等直接推出那些系数。

## 由测试函数旋转到虚轴

设 $\omega=2\pi\xi$，令 $N$ 把 $L^2(0,\infty)$ 的向量零延拓后作 Mathlib 的负号 Fourier 变换，定义
$$
p(\xi)=(1-i\omega)^{-1},\qquad
(J_BF)(\xi)=e^{2iB\omega}\frac{G_-(\omega)}{G_+(\omega)}F(-\xi).
$$
在零频给 $J_B$ 的乘子赋零，不影响 $L^2$ 作用。实频共轭对称给出自伴性。记 $X=N^*J_BN$、$W=N^*J_Bp$、$j=\langle p,J_Bp\rangle$，内积第一槽共轭线性。

取 $e_a(s)=e^{-as}$，$a>0$。其线性张成稠密。若 $x$ 与之全正交，则右半平面解析的 Laplace 变换在正实轴上恒零。解析唯一性给出整条垂直线 $1+i\omega$ 上为零。由 Plancherel 可知 $e^{-s}x(s)$ 的零延拓为零。这个论证也用于 [Hardy 逆定理的移植](../output/O4/Hardy/Trace.lean)，无需额外的矩确定性库。

对任意两个探针 $u,v$，各自取 $p$ 或 $Ne_a$，分别配有理函数 $r_p(z)=1/(1-z)$ 或 $r_a(z)=1/(a+z)$。由于 $G_+(t)/G_-(t)=iR(it)$ 对 $t>0$ 成立，负频半线换元后有
$$
\langle u,J_B v\rangle=
\operatorname{Re}\frac1\pi
\int_0^{i\infty} e^{-2Bz}R(z)r_u(z)r_v(z)\,dz.
$$
这里实轴测度为 $d\omega/(2\pi)$。两半轴互为共轭，消去因子 2。对固定上侧射线 $0<\arg\rho<\pi/2$，闭角域 $\arg\rho\le\arg z\le\pi/2$ 中 $R$ 有界，两个有理因子分别为 $O((1+|z|)^{-1})$。故外弧为 $O(1/r)$，内弧为 $O(r)$。可以先对这两个探针旋转到 $\rho$，所有边界积分均绝对收敛，无须在虚轴上解释未加测试因子的分布积分。

令 $L_\rho x(s)=\int_0^\infty e^{-\rho st}x(t)\,dt$，$w(s)=(\rho/\pi)e^{-2B\rho s}R(\rho s)$。取绝对值后用正实尺度的 Laplace 界得到 $\|L_\rho\|\le\sqrt{\pi/\operatorname{Re}\rho}$，且 $w$ 有界。令 $T=L_\rho M_w L_\rho$、$g=L_\rho M_wr_p(\rho\,\cdot)$、$C=\int_0^\infty w(s)r_p(\rho s)^2\,ds$。这里 $L_\rho$ 的对称性针对不取共轭的双线性配对。令 $K$ 表示点态共轭。上述探针计算和稠密性给出
$$
X=(T+KTK)/2,\qquad W=(g+Kg)/2,\qquad j=\operatorname{Re}C.
$$
第一式右边是复线性算子。其积分核是在核上取实部，并非在输出向量上取实部。两边都保持原本的 $L^2$ 语义。这三式就是 [Represents](../output/O4/Sector/Physical.lean) 的来源。

## 不依赖 B 的正下界

[Gamma.Phase](../output/O4/Gamma/Phase.lean) 给出一个代数途径。取 $s=it/2$，$t\ge0$，记
$$
P_n=\prod_{k=0}^{n-1}\left(\frac{s+k+1/2}{s+k+1}\right)^2,\qquad w=s+n.
$$
归纳保持 $\operatorname{Re}P_n\ge0$、$\operatorname{Im}P_n\ge0$、$\operatorname{Re}(P_nw)\ge0$。单个未平方的商实部不小于虚部，虚部非负。这由 $\operatorname{Im}w/2\le(\operatorname{Re}w+1/2)(\operatorname{Re}w+1)+(\operatorname{Im}w)^2$ 得到。因此新乘积虚部非负。又有
$$
P_{n+1}(w+1)=P_nw+\frac{P_n}{4(w+1)}.
$$
右边实部非负，再由 $\operatorname{Re}(w+1)>0$ 反推新乘积实部非负。Euler 极限给 $H(it)^2=\lim 2nP_{n+1}$，故 $R(it)=\overline{H(it)}/H(it)$ 位于第四象限的闭单位弧上。令 $c_0=(1-i)/2$。则 $|R(it)-c_0|\le1/\sqrt2$。

在负频半轴把 $iR(it)$ 换为 $ic_0$，正频半轴取共轭，平移因子不变。得到 $J_0$，由 Plancherel 有 $\|X-N^*J_0N\|\le1/\sqrt2$。此时只用两个 $Ne_a$ 探针，因子中无正实极点，可将虚轴旋转到正实轴。设 $D=M_{e^{-Bs}}L_1$，则
$$
N^*J_0N=\frac1{2\pi} D^*D,\qquad
I+X\ \ge\ (1-1/\sqrt2)I .
$$
这是 [Hankel.Gap](../output/O4/Hankel/Gap.lean) 的论证。它避开紧扰动和特征值排除。在已验证的 [Sector.Dissipative](../output/O4/Sector/Dissipative.lean) 中，任意这样的正下界即足以推出离散转移范数严格小于一。

## 投影与独立能量

根据 [Bethe 的半平面推导](../draft/Bethe/Physical.md)，把去掉源极点后的负正则部分记作 $U$，把归一化密度变换记作 $Y$。[Bethe.Boundary](../output/O4/Bethe/Boundary.lean) 已从有限区间方程证明二者在右半平面的 Hardy 条件。令 $Nx=U(i\omega)$，$\mathcal Y=Y(-i\omega)$。Paley–Wiener 与互补半轴支撑给
$$
N^*\mathcal Y=N^*p=0,\qquad
\mathcal Y=(p-Nx)+J_B(p-Nx),\qquad
E=2Y(1)=2\langle p,\mathcal Y\rangle.
$$
使用 $N^*N=I$、$\|p\|^2=1/2$ 和 $J_B$ 自伴，先投影再与 $p$ 配对，得到
$$
(I+X)x=W,\qquad E=1+2j-2\langle W,(I+X)^{-1}W\rangle.
$$
此处 $E$ 始终来自题面的独立密度。[Hankel.Energy](../output/O4/Hankel/Energy.lean) 的 `energy_identity` 已由 Lean 核验，见[类型及传递公理](check/Gap.txt)。随后才使用轮廓的跃变与离散消去。在双源矩中 $z=1$ 的简单极点留数为 $-e^{-2B}$，故保留独立体项 $-2i\nu$。有关留数和归一化见 [Gamma 记录](../draft/Gamma/STATUS.md)，有关按扇区总阶绝对收敛见 [Sector 记录](../draft/Sector/STATUS.md)。

## English terminology

| 中文 | English | Proof interface |
| --- | --- | --- |
| 相切圆盘、上侧和 | tangent disc and upper-lateral sum | HasUpperGevrey.isUpperSum |
| 跨射线平方可积性 | square integrability after changing rays | cone overlap and analytic uniqueness |
| 实部核压缩 | compression of the real-part kernel | Hankel.represents |
| 正下界 | coercivity of the physical compression | Hankel.X_gap |
| 独立能量的投影公式 | projection identity for the independent Bethe energy | Hankel.energy_compressed |
| 按总阶分组 | summation in total sector order | Sector.sum_of_solution |

## 四个归约条件 / The four hypotheses

稿件版本为 `o4-sigma-model@461ff0a`。对照 `research-task/task/research-swarm/lean/review/borel-paper.md` 的独立审读，读取时 SHA-256 为 `470fc76ff628c8c191a54b45d7af98fe1620d9917311c5d59158a1b7f5dc43bb`。本节以[归约的 Lean 类型](check/Reduction.txt)为准。下表是对应关系，编译进度见[状态](STATE.md)。

| 前提 | 论文中的量 | Formal identification |
| --- | --- | --- |
| `hg` | 第 3 节的旋转余项及各边的共同初段 | A single physical entry on the whole interval agrees locally with each admissible ray. Its rotated coefficients are the pinned BBV coefficients. |
| `hv` | 式 (4.4)、(4.6) 和实轴压缩 | Use the half-line isometry, the reflected unit source, the shifted reflection and the column $V_B e_j^{\rm disc}=r_{j+1} e^{-2(j+1)s}$. The pole coordinate is $d_j=r_{j+1}/(1-2(j+1))$. |
| `hm` | 式 (6.5) 的反射方程与源测试 | In the paper's convention $z=-i\omega$, the two traces are $Y(z)$ and $U(-z)$. In Lean, $U=-\mathrm{regularQ}$. The latter identity fixes the sign at zero. |
| `he` | 式 (2.2)、(4.9)–(4.10)、(6.7) 与三项跃变 | Compare the kernel, the single-source vector and the double-source scalar separately. The four label combinations then follow by evaluating the common inverse on each column. |

取 $T=X-iVV^*$，$g=W-iVd$，$C=j-i\langle d,d\rangle+i\nu$。由 $W$、$V$ 的列和 $d$ 都是实值，输出行满足
$$
f(x)=\int_0^\infty g(t)x(t)\,dt
=\langle W,x\rangle-i\langle d,V^*x\rangle .
$$
这是 [commonTest](../output/O4/Sector/Physical.lean) 和 [Model.edge](../output/O4/Hankel/Projection.lean) 所用的符号。内积第一槽共轭线性，直接写 $\langle g,x\rangle$ 会给 $+i$。标量中的 $+i\nu$ 来自双源在 1 的留数，最后解出独立能量时得到 $-2i\nu$。

The output is a complex-linear functional of the second slot. The contour pairs without conjugating $g$. This distinction fixes the sign of the discrete row. The double-source residue contributes only to the scalar term. The row and the column must be checked separately before the finite ordered paths are summed.
