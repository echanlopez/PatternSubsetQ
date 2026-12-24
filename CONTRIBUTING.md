# Contributing to PatternSubsetQ

Thank you for your interest in contributing to **PatternSubsetQ**.

This repository hosts a decision procedure for the inclusion of Wolfram Language
patterns and an application of it to the audit of rules and definitions. Its value
rests on one property: a definite answer is never a guess. Contributions are welcome,
provided they keep that property.

---

## Scope of contributions

We welcome contributions that:

- Report a definite answer that is wrong, with the smallest input that shows it
- Extend the supported patterns, with an argument for correctness and random tests against `MatchQ`
- Decide cases that are now `Indeterminate`
- Add well-motivated examples or test cases
- Improve documentation without altering meaning

We generally do **not** accept:

- Heuristics that return `True` or `False` without a proof or a verified witness
- Changes that evaluate tests, conditions or definitions of the user
- Purely stylistic refactors without technical motivation

---

## Code principles

- **`True` is a statement about all canonical expressions**, never about a sample
- **`False` always carries a witness** that `MatchQ` confirms, or one that follows from the automaton
- **`Indeterminate` is a valid answer**, and its reason is always reported
- **No user code is evaluated**: tests and conditions are bounded, not called
- **`MatchQ` is the reference**: when the automaton and the kernel disagree, the automaton is wrong

---

## Workflow

1. Fork the repository
2. Create a feature branch
3. Make your changes with clear intent
4. Run `PacletSource/Tests/PatternSubsetQ.wlt` in a fresh kernel and make sure every test passes
5. Commit using descriptive messages
6. Open a pull request explaining *why* the change is correct

---

## Licensing

By contributing to this repository, you agree that your contributions
will be released under the **MIT License**.
