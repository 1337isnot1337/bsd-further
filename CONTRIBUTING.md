# Help shorten the weak BSD proof

A useful pull request can be as small as one lemma. A shorter argument, a failed build with a reproducible error, or a check of a proof someone else changed all help.

## Pick a starting point

* **New to this proof?** [Issue #1](https://github.com/1337isnot1337/bsd-further/issues/1) asks for a finite sum of prime weights in an interval of length one. The file imports only Mathlib.
* **Interested in asymptotics?** [Issue #2](https://github.com/1337isnot1337/bsd-further/issues/2) asks whether a limit argument in the three-label width bound can be simpler.
* **Found a different shortcut?** Check the [open PRs](https://github.com/1337isnot1337/bsd-further/pulls) and [issues](https://github.com/1337isnot1337/bsd-further/issues) for the lemma name. A comment or a draft PR helps others see what you're trying. A proof sketch is welcome even if you don't write Lean.

## Check one change

Fork the repository and make a branch from the latest `main`. From the root of your checkout, [Elan](https://github.com/leanprover/elan) selects the Lean version pinned in `lean-toolchain`.

To inspect the size of the proof you only need Lean. The second command lists the local files reachable from the theorem.

```sh
lean --run checks/Closure.lean
lean --run checks/Closure.lean . --list
```

For a proof change, fetch the pinned dependencies and Mathlib cache once. Then build just the module you're editing. For example, for issue #1 run

```sh
lake exe cache get
lake build OAI.NumberTheory.BSD.RADCOM.C15.SmallPolynomial
```

A module name is the path with slashes replaced by dots and the `.lean` suffix removed. If you change a statement or an import, try a direct caller too. You can find those with

```sh
git grep -F 'import OAI.NumberTheory.BSD.RADCOM.C15.SmallPolynomial' -- OAI
```

For a larger change, [the verification notes](STATUS.md#reproduction) list focused checks, the full build and the independent comparator. A focused check is enough to open a PR. Say which commands passed, which failed and what you couldn't run. If you found a failure, include your commit, the command and the first error.

## What makes a useful reduction?

Explain the step that became unnecessary. For example, [starting induction on a line](OAI/NumberTheory/HeckeWeil/Flats/Induction.lean) let us remove a separate construction of a plane. A clearer proof can be worthwhile even when no files disappear.

Keep the theorem, the comparator challenge and the pinned dependencies intact. Preserve upstream notices and mark changes to upstream files. You can copy the first comment from [the induction example](OAI/NumberTheory/HeckeWeil/Flats/Induction.lean). Avoid proof holes, new axioms and new unproved hypotheses. The [endpoint check](checks/Proof.lean) allows only `propext`, `Classical.choice` and `Quot.sound`.

## Open the PR

Describe the old and new arguments and link any related issue. Keep unrelated formatting changes separate. You can leave the shared README counts and history to the maintainer.

The PR check compares reachable project modules, lines and bytes before and after your changes. It also flags missing imports, unreachable tracked modules and changes to the comparator challenge. To run it locally after committing, use `scripts/check-imports.sh`. To include a comparison, pass a local base commit, for example `scripts/check-imports.sh main`. The check parses the imports. Only a Lean build checks the proofs.
