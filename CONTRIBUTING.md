# Contributing to Hodge Tensor

This guide applies to human contributors and coding agents. Everything needed
to build and review a contribution should be available from a public clone.

## Working on a proof

1. Check the current branch, revision, local changes and related open pull
   requests. Keep unrelated edits intact. Pick a single mathematical question
   and name the declaration that would use the answer.
2. State the claim with its quantifiers and hypotheses. Read the actual Lean
   definitions and the surrounding source argument. Identify the first step
   that is missing, and what an example could disprove.
3. Work through that step. An equivalence still needs a proof of one side.
   In a geometric reduction, identify the variety, the comparison maps and
   the actual cycle classes. In a tensor comparison, keep the same indices
   and normalizations in both bounds and account for all errors.
4. Give a reviewer a way to replay the result. Record the named declarations,
   assumptions, commands, outcomes and any unchecked parts. If a route fails,
   show the failed implication or smallest counterexample and state which
   stronger versions remain possible.

### Good starting points

- Read [PeriodRecovery](HodgeBridge/PeriodRecovery.lean) and identify a class of
  varieties for which you can construct the required finite comparisons.
  State exactly which dimensions and codimensions your proof covers.
- In [AdelicSpecialization](HodgeBridge/AdelicSpecialization.lean), construct
  a geometric family satisfying one of the explicit hypotheses, or show why a
  proposed family fails for a specified observer.
- For an ATG argument, trace one estimate from the
  [sources](SOURCES.md) to a Lean statement with its full normalization.
  Explain where the estimate enters the geometric argument.

## Recording sources

Include a **Sources consulted** section in every pull request or research
report. List every paper, preprint, exposition, discussion, external codebase
and material project file you consulted. Group related declarations from
the same revision. Include leads you rejected and comparisons that did not
improve the result. If you used no external sources, say so.

| Record | What another contributor needs |
| --- | --- |
| Identity | Author or project, title, stable URL or DOI, version or full commit SHA. For a local file use its path and the base revision. |
| Location | Theorem, page, equation, section, or exact Lean module and declaration. |
| Role | State whether you used, adapted, compared or ruled it out. Give the relevant hypotheses, the claim you checked and where it enters the work. |
| Limits | Record missing hypotheses, differences in notation or normalization, errors, and anything you could not verify. Mark inaccessible leads as unread. |

Keep sources needed to understand or reproduce a result in the
[public register](SOURCES.md) or a nearby module docstring, linked to the
affected theorem. Put exploratory reading and dead ends in the pull request.
Cite both a mathematical argument and any separate implementation you used.
Check the licence before adapting material. Do not upload private notes,
prompts, credentials, local paths or third-party PDFs.

## Agent handoff

Use the [pull request template](.github/pull_request_template.md) for a
reviewable handoff, even when reporting work without opening a pull request.
Identify agent-assisted work and distinguish Lean-checked claims, informal
derivations, experiments and open steps. Report checks you skipped or that
failed. Leave one specific next mathematical question. Keep changes to the
target statement, trust boundary or dependency pins explicit and separate
from proof work, and obtain maintainer agreement before changing them.

## Proof source

- Do not add project-local axioms, `admit`, `native_decide`, bodyless constants,
  opaque proof shortcuts, or `sorry` outside the deliberate Challenge statement
  surface.
- Preserve exact quantifiers and hypotheses. Numerical work may verify a proved
  finite remainder. It may not replace an arbitrary parameter.
- Prefer small modules with narrow, sorted, nonredundant imports.
- Keep `#check`, `#print`, `#eval`, `#reduce`, tactic suggestions, and other
  discovery commands out of committed proof modules.
- Document the mathematical content and proof role of every owned module.

## Mathlib candidates

Put project-independent results with plausible upstream value under
`LegendreTensor/Mathlib/`, export them from
`LegendreTensor/Mathlib.lean`, and update `MATHLIB_PORTING.md`. Paths below
that directory should mirror the proposed Mathlib destination. Candidate files
use their eventual upstream namespace and Mathlib's source, documentation,
naming, formatting, testing, and licence conventions.

Candidate modules may import only narrow Mathlib/Core modules or other
candidates. They may not import the project's definitions, helpers, proof
branches, assembly, Challenge/Solution, or third-party project libraries. Run
the architecture audit and build each candidate before its first project
consumer.

## Sibling reuse

Before reproving a general lemma that is absent from the pinned Mathlib, check
`SIBLING_CAPABILITIES.md`. Treat it as a discovery index, not a proof or
compatibility guarantee. Open the named declaration at an exact published
commit. Audit its statement, licence, toolchain, direct and transitive imports,
placeholders, and axioms. Record the repository, full SHA, original name,
renaming, and attribution in this project. Prefer an existing sibling Mathlib
candidate. Otherwise extract only the minimum project-independent closure into
this project's candidate layer or pin the sibling dependency explicitly.

## Python and experiments

Public Python must be reproducible, typed, formatted, lint-clean, and tested.
Record the tested statement, parameter domain, worst case or first
counterexample, and code revision. Commit experiment data only when it is
reasonably sized, relevant to the mathematical account, and documented with its
generator and meaning.

## Public boundary

Never stage local research state or AI working files. `python scripts/check.py`
audits the Git index, but contributors must also review `git status` before a
commit. The prohibited roots include `.agents/`, `.research/`, `.codex/`,
`AGENTS.md`, and `PLANS.md`.

## Verification

Build the changed module first and then its callers. Follow the
[setup instructions](README.md#build-and-verify) for the pinned dependencies.
For example, from the project root you can run

```sh
lake build LegendreTensor.Mathlib.Algebra.GradedCrossing
lake -d HodgeBridge build PeriodRecovery
lake -d HodgeBridge build
python scripts/check.py --profile research
```

Run the separate bridge build for changes to HodgeBridge or its dependencies.
The root research profile does not compile that project. Audit important new
theorems with `#print axioms` in a temporary file or via Lean’s standard input,
then include the exact output in your report. Review both staged and unstaged
diffs. Report any skipped metadata checks. The Comparator placeholder cannot
certify the rational Hodge conjecture.

Release work additionally requires the full Palomar profile, paper,
Comparator, NanoDa, clean Git state and an audit of the exact public commit.

## Licence

Contributions are accepted under the repository's Apache-2.0 licence unless
explicitly agreed and marked otherwise. Preserve applicable third-party
notices and submit only material you are authorized to license. The paper's
additional CC-BY-4.0 option and generated-distribution scope are documented in
[LICENSING.md](LICENSING.md).
