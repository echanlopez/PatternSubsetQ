![License](https://img.shields.io/badge/license-MIT-blue.svg)
![Release](https://img.shields.io/github/v/release/echanlopez/PatternSubsetQ)
![Wolfram Language](https://img.shields.io/badge/Wolfram%20Language-15.0%2B-red.svg)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25614045.svg)](https://doi.org/10.5281/zenodo.25614045)

# PatternSubsetQ
Certified inclusion of Wolfram Language patterns, with an audit of rule lists and definitions.

> **PatternSubsetQ** is a Wolfram Language paclet that answers a simple question: *does every expression that matches one pattern also match another?* A positive answer comes from a **tree automaton** built from both patterns, a negative answer carries a **counterexample**, and any other case is reported as `Indeterminate` with its reason. A definite answer is never a guess.
>
> The same engine **audits rules and definitions**. It finds rules that can never be used, cases that no rule handles, and pairs of rules whose order matters, each with a proof or a witness.
>
> **Project status:** *Version 1.0.0, research software archived on Zenodo, [doi:10.5281/zenodo.25614045](https://doi.org/10.5281/zenodo.25614045).* The paclet has 5 documented functions, a guide page, a tech note on the theory, an executable example notebook and a test suite. Its results refer to **canonical expressions**; the exact scope is given in [Domain of Validity](#-domain-of-validity).

___

## 📦 PatternSubsetQ
<p align="center"> <img src="./assets/patternsubsetq_logo.png" alt="PatternSubsetQ logo" width="760"/> </p> <p align="left"> <b>The two questions of the paclet: a pattern whose matches lie inside those of another one, and a witness that shows when the converse fails.</b> </p>

___

## 🔍 Overview

A list of rules is applied from the first to the last, and the first rule that matches decides. This convention hides three kinds of mistakes: a rule can be **dead**, because the earlier ones take all of its cases; a case can be **missing**, because no rule handles it; and the **order** of two rules can matter without anyone having noticed.

The kernel orders the definitions of a symbol by generality when it can compare their patterns, but it does not know, for example, that every rational number satisfies `NumberQ`. A definition for `_Rational` written after one for `_?NumberQ` stays there and is never used.

PatternSubsetQ settles these questions by inclusion of patterns:

* **The engine** decides inclusion for structural patterns, sequences and the standard numeric and string tests.
* **The certificate** of every answer states the method, the counterexample or the reason why no answer was reached.
* **The audit** applies the engine to lists of rules and to the definitions of a symbol, and can remove the dead rules.

### Mathematical Foundation

**Inclusion on a universe.** Let $\mathcal{U}$ be the set of canonical expressions and let $L(p)$ be the set of the expressions of $\mathcal{U}$ that match the pattern $p$. The function decides

$$
L(p) \subseteq L(q) \quad\Longleftrightarrow\quad L(p) \setminus L(q) = \varnothing .
$$

**Match sets.** Let $S$ be the finite set of subpatterns of $p$ and $q$. Each expression $e$ has a *match set*

$$
\mu(e) = \lbrace\mkern3mu s \in S : e \in L(s) \mkern3mu\rbrace,
$$

and the match set of $h[e_1, \dots, e_n]$ depends only on $\mu(h), \mu(e_1), \dots, \mu(e_n)$. The match sets are therefore the states of a **deterministic bottom-up tree automaton**. Its transitions read the arguments as a word, since `__`, `___`, `..` and `PatternSequence` describe regular languages of arguments. The reachable states are computed by saturation, and

$$
L(p) \subseteq L(q) \quad\Longleftrightarrow\quad \text{no reachable state contains } p \text{ without } q .
$$

Each state keeps one expression that reaches it, so a state that contains $p$ without $q$ gives a counterexample at once.

**Opaque tests.** A test or a condition of the user is never evaluated. A pattern $p$ that contains them is enclosed between two patterns without them,

$$
L(p^{-}) \subseteq L(p) \subseteq L(p^{+}),
$$

and the inclusion $L(p^{+}) \subseteq L(q^{-})$ proves $L(p) \subseteq L(q)$, whatever the tests do.

**Audit of rules.** For the rules $p_1 \to r_1, \dots, p_n \to r_n$ and a domain $C$, the rule $i$ is unreachable, and the list is exhaustive, when

$$
L(p_i) \cap C \subseteq \bigcup_{j \lt i} L(p_j)
\qquad\text{and}\qquad
C \subseteq \bigcup_{j=1}^{n} L(p_j) .
$$

-----

## ✨ Key Features

- Three honest results: `True` (proved), `False` (refuted by a counterexample) and `Indeterminate` (with its reason)
- Sequence patterns (`__`, `___`, `..`, `...`, `PatternSequence`), `Alternatives`, `Except`, `Verbatim`, `HoldPattern`, named patterns and defaults
- Certified knowledge of `IntegerQ`, `StringQ`, `NumberQ`, `ExactNumberQ` and `InexactNumberQ`
- Tests, conditions and definitions of the user are **never evaluated**
- Audit of lists of rules and of the definitions of a symbol, with an optional domain
- Diagrams of an audit, ready for documents and reviews
- **Runtime comparison with `MatchQ`** on one expression for each reachable state, when the patterns have no opaque parts
- Reference documentation for the 5 functions with Basic Examples, Scope, Applications, Properties & Relations, Possible Issues and Neat Examples, plus a guide page and a tech note on the theory
- Test suite with 33 verification tests

___

## 📐 Conceptual Architecture

```
patterns or rules
   │
   ├── normal form ── supported constructs, opaque parts, reasons
   │
   └── automaton of match sets ── reachable states, one expression for each
             │
             ├── comparison with MatchQ
             │
             ├── inclusion ── PatternSubsetQ, PatternDisjointQ
             └── audit ── RuleAudit, PruneRules, RuleAuditPlot
```

The automaton is the only source of `True`. The audit adds no rules of its own: it states each question as an inclusion.

___

## 📑 Table of Contents

- [🔧 Minimum Requirements](#-minimum-requirements)
- [🚀 Installation](#-installation)
- [🧪 Basic Usage](#-basic-usage)
- [🖼️ Gallery](#️-gallery)
- [🧩 API Summary](#-api-summary)
- [🎯 Domain of Validity](#-domain-of-validity)
- [⚠️ Possible Issues](#️-possible-issues)
- [🔬 Validation](#-validation)
- [📚 Context and Related Work](#-context-and-related-work)
- [👥 Author's Contributions Statement](#-authors-contributions-statement)
- [🙏 Acknowledgments](#-acknowledgments)
- [🔮 Future Directions](#-future-directions)
- [📄 License](#-license)
- [📌 Citation](#-citation)
- [📋 Development](#-development)

## 🔧 Minimum Requirements

- Wolfram Language / Mathematica **15.0 or later**
- Developed and tested with **15.0.1** on Windows
- No external dependencies

## 🚀 Installation
### Option 1: Install directly from GitHub

```mathematica
PacletInstall[
  "https://github.com/echanlopez/PatternSubsetQ/releases/download/v1.0.0/EChanLopez__PatternSubsetQ-1.0.0.paclet"
]
```
Then load the package:

```mathematica
Needs["EChanLopez`PatternSubsetQ`"]
```

### Option 2: Local installation (development)

```mathematica
PacletDirectoryLoad["/path/to/PatternSubsetQ/PacletSource"];
Needs["EChanLopez`PatternSubsetQ`"]
```

The documentation is then available in the Documentation Center under **EChanLopez/PatternSubsetQ**, starting from the guide page *Certified Pattern Inclusion*.

## 🧪 Basic Usage

Every canonical expression with head `Real` satisfies `NumberQ`, but not conversely:

```mathematica
PatternSubsetQ[_Real, _?NumberQ]
(* True *)

PatternSubsetQ[_?NumberQ, _Real, "Certificate"][["Result", "Witness"]]
(* <|"Result" -> False, "Witness" -> HoldComplete[5]|> *)
```

Sequences are compared as languages. Arguments in groups of four are also in groups of two:

```mathematica
PatternSubsetQ[f[PatternSequence[_, _, _, _] ..], f[PatternSequence[_, _] ..]]
(* True *)
```

Two patterns with a common match:

```mathematica
PatternDisjointQ[f[_Integer ..], f[_, _], "Certificate"]["Witness"]
(* HoldComplete[f[5, 5]] *)
```

Find a dead rule and a missing case, and remove the dead rule:

```mathematica
rules = {_?NumberQ -> "number", _Rational -> "fraction", _String -> "text"};

RuleAudit[rules, _?NumberQ | _String | _Symbol][[{"Unreachable", "Exhaustive", "Uncovered"}]]
(* <|"Unreachable" -> {2}, "Exhaustive" -> False, "Uncovered" -> HoldComplete[x]|> *)

PruneRules[rules]
(* {_?NumberQ -> "number", _String -> "text"} *)
```

Audit the code generator of a small translator on the expression trees that its parser produces:

```mathematica
emit[x_?NumberQ] := num[x];
emit[r_Rational] := frac[r];
emit[s_Symbol] := var[s];
emit[add[x_, y__]] := sum[x, y];
emit[mul[x_, y_]] := product[x, y];

RuleAuditPlot[emit, {_?NumberQ | _Symbol | add[_, __] | mul[_, __]}]
```

<p align="center">
  <img src="./docs/rule_audit_translator.png" alt="Audit of the definitions of a code generator" width="440">
</p>

The definition for rational numbers is never used, and products with three factors are not handled. The notebook `Examples/PatternSubsetQ_RuleAudit.nb` develops this example, repairs the generator, and checks an audit against a direct computation.

## 🖼️ Gallery

<p align="center">
  <img src="./docs/rule_audit_overlaps.png" alt="Audit of a list of eight rules" width="430">
  <img src="./docs/numeric_lattice.png" alt="Order of inclusion of the numeric patterns" width="400">
</p>
<p align="left"><b>Left:</b> audit of a list of eight rules. Red arrows join each dead rule with the rules that cover it, and gray arcs join the rules whose order matters. <b>Right:</b> order of inclusion of the numeric patterns, computed with <code>PatternSubsetQ</code>.</p>

<p align="center">
  <img src="./docs/guide_page.png" alt="Guide page of the paclet" width="560">
</p>
<p align="left"><b>The guide page</b> of the paclet in the Documentation Center.</p>

## 🧩 API Summary

| Function | Purpose |
|---|---|
| `PatternSubsetQ[p, q]` | test whether every canonical expression that matches `p` also matches `q` |
| `PatternSubsetQ[p, q, "Certificate"]` | the result with its method, its counterexample or its reason |
| `PatternDisjointQ[p, q]` | test whether no canonical expression matches both patterns |
| `RuleAudit[rules]`, `RuleAudit[rules, domain]` | unreachable rules, overlaps, and exhaustiveness on a domain |
| `RuleAudit[f]`, `RuleAudit[f, {p1, p2, ...}]` | the same audit for the definitions of a symbol |
| `PruneRules[rules]` | remove the rules that are proved unreachable |
| `RuleAuditPlot[...]` | diagram of an audit |

The option `TimeConstraint` limits the time of each decision (10 seconds by default). The keys of the associations returned by `"Certificate"` and by `RuleAudit` are listed in the reference pages.

## 🎯 Domain of Validity

**Canonical expressions.** The universe consists of the expressions built from symbols, strings and numbers that evaluate to themselves, in which `Integer`, `Real`, `Rational`, `Complex` and `String` occur only as heads of atoms. Associations, sparse arrays, byte arrays and other raw objects are outside it, and so are expressions whose definitions change the result of the certified tests.

**What each answer means.**

| Result | On canonical expressions | On all expressions |
|---|---|---|
| `True` | the inclusion holds | it can fail |
| `False` | the inclusion fails | the inclusion fails |
| `Indeterminate` | not established | not established |

The restriction is necessary. `Real[2]` has head `Real` and is not a number, so on all expressions `_Real` is not contained in `_?NumberQ`:

```mathematica
{MatchQ[Real[2], _Real], MatchQ[Real[2], _?NumberQ]}
(* {True, False} *)
```

**What the audit assumes.** Rules are applied in order, to canonical expressions, as in `Replace`. A rule that is dead under this convention can still act on an expression that is not canonical. For the definitions of a symbol, the order is the one that the kernel keeps in `DownValues`, and the arguments are those that reach the definitions after evaluation.

**What is not decided.** These constructs give `Indeterminate`:

- names that occur more than once, such as `f[x_, x_]`
- patterns with heads of attributes `Flat`, `Orderless` or `OneIdentity`
- literal real numbers
- tests and conditions of the user, when the two enclosing patterns do not settle the question

## ⚠️ Possible Issues

| Situation | What happens | What to do |
|---|---|---|
| A test or a condition of the user decides the question | `Indeterminate`, reason `"OpaqueUndecided"` | use a certified test, or compare the patterns without it |
| A name occurs twice | `Indeterminate`, detail `"RepeatedPatternNames"` | compare with distinct names, which gives a larger pattern |
| Rule after a rule with a condition | reported as undecided if only the condition could leave cases for it | inspect the condition |
| Large patterns with many sequences | the number of states grows quickly and the time limit can be reached | increase `TimeConstraint` or split the pattern |
| Attributes or definitions change after an audit | the result refers to the state at the time of the call | repeat the audit |

___

## 🔬 Validation

The theory guarantees the method for the automaton. The agreement between the automaton and `MatchQ` is an empirical statement, and it was tested in Wolfram Language 15.0.1:

| Check | Size | Outcome |
|---|---|---|
| Random pairs of a pattern and an expression, against `MatchQ` | 18,040 | 16,852 decided, no disagreement; the rest are unsupported and `Indeterminate` |
| Random inclusion problems, against sampled expressions | 900 | no unsound answer |
| Random lists of rules, with 78 test expressions | 260 | 201 dead rules removed, no change of result |
| Random disjointness problems | 500 | no error |
| Test suite of the paclet | 33 | all tests pass |

These checks do not replace a formal proof of the correspondence with the kernel. For this reason every call without opaque parts repeats a comparison with `MatchQ` for its own patterns, and gives `Indeterminate` with the reason `"InternalCheckFailed"` if there is any difference.

___

## 📚 Context and Related Work

The question belongs to the theory of regular tree languages. Expressions with any number of arguments are unranked trees, and the automata that read them are known as *hedge automata*. The same idea supports the type systems for XML, where the inclusion of types is an inclusion of tree languages, and the warnings about redundant and missing cases of functional languages. Patterns with repeated names are different in nature: for string patterns with repeated variables, inclusion is undecidable in general.

**References**

- H. Comon, M. Dauchet, R. Gilleron, F. Jacquemard, D. Lugiez, C. Löding, S. Tison and M. Tommasi, *Tree Automata Techniques and Applications* (2008). No DOI; [HAL hal-03367725](https://hal.inria.fr/hal-03367725)
- H. Hosoya, J. Vouillon and B. C. Pierce, *Regular expression types for XML*, ACM Trans. Program. Lang. Syst. **27**(1), 46–90 (2005). [doi:10.1145/1053468.1053470](https://doi.org/10.1145/1053468.1053470)
- T. Jiang, A. Salomaa, K. Salomaa and S. Yu, *Decision problems for patterns*, J. Comput. Syst. Sci. **50**(1), 53–63 (1995). [doi:10.1006/jcss.1995.1006](https://doi.org/10.1006/jcss.1995.1006)

___

## 👥 Author's Contributions Statement

- **Ramón Eduardo Chan López** (SECIHTI-DACB-UJAT, [ORCID 0009-0003-7712-7907](https://orcid.org/0009-0003-7712-7907)): *Original Idea, Conceptualization, Methodology, Software (Lead Architect & Developer), Formal Analysis, Investigation, Writing – Original Draft, Validation, Package Maintenance.*

___

## 🙏 Acknowledgments

The author thanks [Kirill Vasin](https://community.wolfram.com/u/polepostmail/summary), whose question about the comparison of patterns motivated this work, for his comments on an early version and for the suggestion to publish it as a package.

___

## 🔮 Future Directions

- Decidable cases of patterns with repeated names
- Heads with attributes `Flat` and `Orderless`
- More certified tests, with their relations
- Audit of `Switch`, `Cases` and `UpValues`

___

## 📄 License

This project is released under the MIT License.

___
## 📌 Citation

If you use this software in academic work, please cite the software release:

```bibtex
@software{ChanLopez_PatternSubsetQ_2026,
  author    = {Chan-L{\'o}pez, Ram{\'o}n Eduardo},
  title     = {PatternSubsetQ: Certified Inclusion of Wolfram Language Patterns and Audit of Rules},
  version   = {1.0.0},
  year      = {2026},
  publisher = {Zenodo},
  doi       = {10.5281/zenodo.25614046},
  url       = {https://doi.org/10.5281/zenodo.25614046}
}
```

To cite every version at once, use the concept DOI [10.5281/zenodo.25614045](https://doi.org/10.5281/zenodo.25614045), which always resolves to the latest release.

## 📋 Development

For maintainers and contributors:

- [Release checklist](docs/RELEASE_CHECKLIST.md)
- [Changelog](CHANGELOG.md)
- [Contributing](CONTRIBUTING.md)
