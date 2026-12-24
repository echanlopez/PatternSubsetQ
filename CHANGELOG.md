# Changelog

All notable changes to this project are documented in this file.

The format follows [Keep a Changelog](https://keepachangelog.com/en/1.0.0/),
and the project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html)
as far as applicable to research software.

---

## [1.0.0] - 2026-12-24
**GitHub Release:** v1.0.0 | **Paclet Version:** 1.0.0

### Added
- **Initial public release**
- `PatternSubsetQ`: certified inclusion of Wolfram Language patterns, with three results (`True`, `False`, `Indeterminate`) and a certificate with the verified counterexample
- `PatternDisjointQ`: test whether two patterns have a common match, with a witness
- `RuleAudit`: unreachable rules, missing cases and pairs of rules whose order matters, for lists of rules and for the definitions of a symbol
- `PruneRules`: removal of the rules that are proved unreachable
- `RuleAuditPlot`: diagram of an audit
- Runtime comparison of the automaton with `MatchQ` when the patterns have no tests or conditions of the user
- Reference pages for the 5 functions, a guide page, a tech note on the theory and the release notes
- Test suite with 33 verification tests
- Executable notebook `Examples/PatternSubsetQ_RuleAudit.nb`

### Notes
- All results refer to canonical expressions; see *Domain of Validity* in the README
- Requires Wolfram Language 15.0 or later; developed and tested with 15.0.1 on Windows

[1.0.0]: https://github.com/echanlopez/PatternSubsetQ/releases/tag/v1.0.0
