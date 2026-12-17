# 允许重复区组的体积间隙猜想

**Jason Gray 已在 [2026 年 11 月的预印本](https://doi.org/10.5281/zenodo.24600982)中解决了允许重复区组的体积间隙猜想。** 在本仓库发布之前，他也已[公开了 Lean 4 证明](https://github.com/lefttosolve2/open-math-agents/issues/111378)。

本仓库给出该结论的另一份 Lean 4 证明。若非空 trade 的体积 $s \lt 2^{t+1}$，则差值 $2^{t+1}-s$ 必为 2 的幂。

[English](README.md) · [数学证明导读](docs/proof.md) · [原题逐项核对](docs/fidelity.md) · [复验说明](docs/verification.md)

## 原题

固定 $v \gt k \gt t \gt 0$。在同一个 $v$ 元点集上，取由 $k$ 元子集组成的两个多重集 $A,B$。一个区组可以在同侧出现多次，两侧支撑不交。

要求每个恰有 $t$ 个点的集合在两侧被包含的次数相同，每个副本都要计入。这样的组合称为 $t\text{-}(v,k)$ trade。两侧的区组总数相等，称为体积 $s=|A|=|B|$。

猜想断言，对每个 $i=0,\ldots,t-1$，都不存在满足下式的体积。

```math
2^{t+1} - 2^{t-i} \lt s \lt 2^{t+1} - 2^{t-i-1}.
```

例如 $t=3$ 时，从 8 到 15 只剩下 8、12、14、15 四个候选值。排除结论对每个固定地集成立。若要实现每个候选值，可能需要扩大地集。

### 一个有重复区组的例子

用 $123$ 表示区组 $\lbrace 1,2,3\rbrace$。取 $t=1,k=3,v=6$，令

```math
A = [123,123,456], \quad B = [124,235,136].
```

两侧各点出现次数都是 $(2,2,2,1,1,1)$，体积为 3。删掉第二个 $123$ 后平衡就会被破坏。[示例程序](scripts/check_trades.py)还展示了怎样把它变成 $t=2$、体积为 6 的有重例子。

## 本地验证

安装 [elan](https://lean-lang.org/install/)、Git 和 Python 3.10 或更新版。仓库已固定 Lean 和 Mathlib 4.36.0。首次安装依赖需要联网。在仓库根目录执行

```sh
python scripts/verify.py --cache
lake build
lake env leanchecker --verbose --fresh Trade.TradeMultisetAudit
```

若要重新编译全部本地源码、核对公理依赖、运行有限算例，并分别从空环境重放三个入口，再运行

```sh
lake env python scripts/verify.py
```

可单独运行 `python scripts/check_trades.py` 查看小规模对照。一般性结论由 Lean 证明。

## 阅读路线

1. [原题陈述](Trade/TradeMultisetAudit.lean#L60)直接使用多重集和两个严格不等式。[`viaContract` 和 `viaChart`](Trade/TradeMultisetAudit.lean#L78) 分别推出这一陈述。
2. [位向量编码](Trade/TradeContract.lean#L9)和[按区组大小分层的关联计数](Trade/ChartTrade.lean#L57)给出两条归约。两条归约共用 [Walsh 分类定理](Trade/WalshClassification.lean#L27)。
3. 将两侧重数之差除以 $2^{t+1}$，所得函数的 Walsh 系数均为整数，绝对值之和为 $s/2^t$。分类定理把小于 2 的正值限制在 $2-2^{-j}$。结合体积的整性即可排除全部禁止区间。
4. [可变地集的体积谱](Trade/TradeGap.lean#L60)还给出了允许改变地集时的反向构造。

## 相关工作与证明范围

[Asgari 与 Soltankhah 第 1–2 页](https://arxiv.org/pdf/0806.1390#page=1)给出了允许重复的定义，并重述了 Mahmoodian 与 Soltankhah 的猜想。[Ghorbani 等 2020 年论文第 2 页](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v27i1p29/pdf/#page=2)区分了有重和无重版本。

- **Jason Gray**，[《The gaps conjecture for trades with repeated blocks》](https://doi.org/10.5281/zenodo.24600982)，Zenodo，2026 年 11 月 27 日。Gray 确定了允许区组以任意重数出现时，小于 $2^{t+1}$ 的全部可实现正体积。2026 年 11 月 29 日（UTC），他公开了 [Lean 4 证明及验证日志](https://github.com/lefttosolve2/open-math-agents/issues/111378#issuecomment-7261775465)，其中也涵盖区组大小固定的情形。
- **A. V. Blinkova**，[《On Gaps in the Volume Spectrum of Combinatorial Trades with Repeated Blocks》](https://doi.org/10.5281/zenodo.25166650)，Zenodo，2026 年 12 月 13 日。这篇俄文预印本也研究了允许重复区组的情形。

感谢 Jason Gray [提醒我们补充引用他的工作](https://github.com/riderdecade/trade-volume-gaps/issues/1)。本仓库不主张该数学结论或其 Lean 形式化的首发优先权。[题意核对](docs/fidelity.md)对照了本仓库的 Lean 定义与原始文献。本项目尚未经过外部同行评审。

代码和文档采用 [Apache-2.0](LICENSE) 许可证。另见[引用信息](CITATION.cff)和[贡献说明](CONTRIBUTING.md)。
