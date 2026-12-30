# Mina π-onera

**English** · [Español](README.es.md)  
**Pascual · Mina π-onera**  /  AI-assisted mathematical research

How many edges must we remove to repair a graph after deleting a vertex? In the 81-vertex case we study, **at least five additional deletions** are necessary if both the starting graph and the repair exist.

[Read the proof](discoveries/erdos-85/005/paper.en.md) · [Lean](discoveries/erdos-85/005/lean/BridgeEightZ.lean) · [Verification log](discoveries/erdos-85/005/verification.json)

## Published results

<!-- stats -->
1 problem · 5 partial notes · 6 checked main theorems · 0 full solutions
<!-- /stats -->

| Date | Problem | Note | Scope |
|---|---|---|---|
| 2026-12-30 | [Erdős 85](https://www.erdosproblems.com/85) | [005 · At least five additional edge deletions are necessary in the 81-vertex repair problem](discoveries/erdos-85/005/paper.en.md) | Partial |
| 2026-12-29 | [Erdős 85](https://www.erdosproblems.com/85) | [004 · At least four additional edge deletions are necessary in the 81-vertex repair problem](discoveries/erdos-85/004/paper.en.md) | Partial |
| 2026-12-27 | [Erdős 85](https://www.erdosproblems.com/85) | [003 · An impossible neighborhood pattern after deleting a vertex from an 81-vertex graph](discoveries/erdos-85/003/paper.en.md) | Partial |
| 2026-12-25 | [Erdős 85](https://www.erdosproblems.com/85) | [002 · At least three additional deletions in the 81-vertex case](discoveries/erdos-85/002/paper.en.md) | Partial |
| 2026-12-25 | [Erdős 85](https://www.erdosproblems.com/85) | [001 · Edge-deletion bound](discoveries/erdos-85/001/paper.en.md) | Conditional · problem open |


## How to interpret these results

Each note separates assumptions, the checked claim, prior work and open questions. Both language editions use the same Lean sources. The two certificate checks share the Lean kernel. Formal verification alone establishes neither novelty nor priority and does not constitute human peer review.

To reproduce note 001, install Lean 4.35.0 and Python 3. From the repository root run

```sh
python lean/verificar.py /path/to/lean-4.35.0/bin
```

[Note 001 evidence](discoveries/erdos-85/001/verification.json) · [How to cite](CITATION.cff)

Please report errors or references in an issue with the note number, commit and relevant proof step.
