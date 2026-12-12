# Independent review protocol

Give the mathematical reader only `Original.md` and its sources, then separately `Strengthening.md` if wanted. Ask them to reconstruct the quantifiers and the lattice, and to try small counterexamples. Do not supply a proposed proof or test data on that pass.

Give the translation reader `Original.md` and `Question.lean`. For the second result add `Strengthening.md` and `ExactQuestion.lean`. Ask for a side-by-side judgment of scope and possible vacuity before supplying any proof. The second sheet imports the first as `Schaper.Question`.

Give a different proof reader the paper after the scope check. Ask for errors in the hand proof independently of the Lean build. For the kernel audit use `lean/Check.lean`, the build commands in the package README and `experiments/audit.py`. Report which check ran, any discrepancies, and which conjectural direction is covered.

A clean build cannot decide whether the formalization captured the source correctly or whether earlier work proved the claim. No external review or publication is represented by this package.

