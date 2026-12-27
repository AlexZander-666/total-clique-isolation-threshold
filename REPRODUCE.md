# 复算指南

先读 QUESTION.md 与 PROOF.md，或打开 output/pdf/threshold.pdf。三页英文稿列有原问题文献和独立证明。形式化的最终陈述是 lean/Contract43.lean 末尾的 `Isolation43.Literal.pair`。它将两个阶集的最小元分别写成 `IsLeast`，同时要求最小阶属于相应集合。所有文件路径均相对于解包根目录。

## 环境与执行

用 Linux、Bash、GNU coreutils、Git、带标准库的 Python 3 及 Lean 4.33.1。将相应版本的 `lean` 和 `leanchecker` 放在 PATH。用于复核的 Lean 提交为 819816b2e0a3bf405af45ae5c7af2491d8f5bee6。指定一个**已有、可信、编译好的** Lake 依赖目录，含 lean/lake-manifest.json 中九个同版 Git 仓库。每个仓库根下都应有 .lake/build/lib/lean。Mathlib 提交为 0df444a360eaa60ab8c11dca51a86af692955474。目录的下一层应能直接看到 mathlib、batteries、Cli 等。脚本只读这些外部目录，检验九个 HEAD，不联网，不验证外部二进制与源码的逐字节对应，也不重新构建外部库。

在解包根目录运行以下命令。把第一行替换为实际绝对路径，最后一个参数是尚不存在的单层子目录。重跑时换一个新目录名。复核包不携带凭据、共享路径或已编译的项目模块。

```bash
PACKAGES=/path/to/compiled/.lake/packages
sha256sum --check SHA256SUMS
bash scripts/replay.sh "$PACKAGES" recheck
```

复算先核包内清单，再从空目录单线程逐项构建，输出位于 recheck。单独运行各项时可依次执行下列命令，同样要求输出目录未存在。

```bash
export LEAN_NUM_THREADS=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
python3 -IB controls.py
python3 -Bs sharp_controls.py
python3 -Bs fixed_check.py
python3 -IB verify.py --packages "$PACKAGES" --out clean
python3 -IB countercheck.py --packages "$PACKAGES" --build clean --out negative
```

## 验收与边界

1. 三份有限对照的末行应分别为 `FIRST controls PASS`、`SHARP controls PASS` 和 `FIXED controls PASS`。程序独立计算最小可行集、各边见证及删除后的连通性，检查三角形、两圈共一点、长三和长四路径、双联络和单联络、混用不同联络点等。具体 k 与图见 expected/*.log。这些检查不枚举全体图。
2. verify.py 按依赖次序对本题全部 11 个模块执行 `lean -j1 -DwarningAsError=true`，再分别执行 `leanchecker --verbose 模块名`。要求 11 次编译和 11 次复放退出码均为 0。复放读取依赖对象，未启用外部依赖的全库重验。整跑时记录见 recheck/build/steps.jsonl 和 recheck/build/summary.json。单独运行 verify.py 时见 clean/ 下同名文件。验证提交的存档位于 verification/ 下。
3. Audit43 输出 119 个具名声明（含定义、实例及定理）的类型与所依赖的公理。输出逐项应与 expected/types.json 和 expected/Audit43.log 相同。公理并集恰为 propext、Classical.choice、Quot.sound。拒绝五种损坏输出，允许跨行公理表。若 Lean 的格式或说法变化，先核版本和实际类型，再查文本差异。
4. countercheck.py 在副本中分别改动九点图见证偏移、最小阶、闭邻域定义、判据阈值。前者由内核判假，后三者使原接口或证明不再通过。不能把赋型失败单独当作改动后命题为假的证明。四件恢复后都须通过。最后再次验证清单。

## 形式化对应

|数学问题|Lean 文件及定位|
|---|---|
|闭邻域、可行集、最小值、两种删除及严格阶限制|Defs43 的 Total、iota、VertexOK、EdgeOK、Orders。Contract43 的 admissible_iff、number_eq、min_exists 直接比对诱导图|
|空集、单点、二点和逐边可换见证|Small43 的 edge_criterion 及其所用引理|
|两种连通性、任意割、全体不交团对及换团净计|Cuts43、Counting43，Lower43 的 no_shared_exit、no_solo、edge_lower、vertex_lower|
|九点例与任意 k 的双联络例|Frame43 的六个圈位保证删点可达，Nine43 以普通 decide 核九点例，Overlap43 做参数化构造。删边由删点及阶数推出|
|同时取到、合法性、全体低阶及空类排除|Isolation43 的 sharp、legal、membership、first_orders，Contract43 的 Literal.pair 展开原始定义，Audit43 直接检查它具有 Canonical 所要求的类型|

全量 Lean 覆盖题目要求的两个最小阶及其原始定义。论文的生成圈描述和形式化中的六圈位论证分别证明同一删除结论。探索阶段长四路的宽松上界、绘图、有限校准样本和文献查新未作为主定理假设。

## 选做的图稿复建

在独立副本中可用 Python ReportLab、pdfLaTeX 与 Poppler 重绘。若无 ReportLab 可直接使用 paper/examples.pdf。绘图脚本先核着色的边和远团。渲染脚本关闭 shell escape，输出 PDF、逐页 PNG 及文字抽取。工具版本会影响 PDF 二进制，正式数学验算无需运行这一步。

```bash
python3 -IB paper/figures.py
bash scripts/render.sh
```
