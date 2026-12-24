# Release checklist

This checklist must be completed before creating a new release or tag.

---

## Versioning

- [ ] Version number updated in `PacletSource/PacletInfo.wl`
- [ ] Version number matches the intended release tag
- [ ] `CHANGELOG.md`, `CITATION.cff` and `.zenodo.json` updated, with the date of the release
- [ ] Tech note *Release Notes* updated

---

## Build and installation

- [ ] `CheckPaclet` reports no issues on `PacletSource/ResourceDefinition.nb`
- [ ] `BuildPaclet` builds every documentation page without failures
- [ ] Local installation via `PacletInstall` succeeds
- [ ] ``Needs["EChanLopez`PatternSubsetQ`"]`` loads without messages

---

## Code quality

- [ ] All public symbols have `::usage` and a reference page
- [ ] No temporary or debug code remains
- [ ] No absolute local paths remain in notebooks or sources

---

## Examples and tests

- [ ] `PacletSource/Tests/PatternSubsetQ.wlt` passes in a fresh kernel
- [ ] `Examples/PatternSubsetQ_RuleAudit.nb` evaluates cleanly
- [ ] Every reference page evaluates without unexpected messages
- [ ] Outputs quoted in `README.md` agree with a fresh kernel
- [ ] After any change of the engine: random comparison with `MatchQ` and with sampled inclusions, without disagreements

---

## Repository state

- [ ] Working tree is clean (`git status`)
- [ ] Commit history is clear and descriptive
- [ ] No untracked or generated files are included

---

## Release

- [ ] Release tag created
- [ ] `.paclet` file attached to GitHub Release
- [ ] Release notes written
- [ ] Installation from the URL in `README.md` succeeds
- [ ] After archiving on Zenodo: DOI added to `README.md` and `CITATION.cff`
