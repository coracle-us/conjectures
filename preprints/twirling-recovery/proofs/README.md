# Exact finite checks

Use Python 3.9 or later with the standard library. From the package root, run the following commands with assertions enabled.

```sh
python3 -B proofs/check_recovery.py > replay.txt
diff -u proofs/recovery_checks.txt replay.txt
python3 -B proofs/recovery.py
python3 -B proofs/recovery.py 4 2 50000 --gap 1/20
```

[check_recovery.py](check_recovery.py) computes the finite measurement second moments in dimensions 2 through 5. For two qubits and four reference particles it integrates the conditional recovery over all 1,296 measurement records using rational quaternion moments. It checks an upper enclosure on charge overlaps for 68,068 shifts, with up to 12 independent Bernoulli variables and probabilities in increments of one quarter. The [reference transcript](recovery_checks.txt) includes the exact trace distance of the two recovered Bell states. The check uses a phase-only upper bound for that example because the universal upper estimate is vacuous at this small reference size.

[recovery.py](recovery.py) checks the measurement design and evaluates 100 reference-budget cases with default arguments. Positional arguments specify the number of data particles, local dimension and reference count, in that order. The gap is a positive lower bound on the smallest failed-test distance. For the example shown the upper estimate is 256/3125 and the target gap is 1/20. The stated estimate guarantees a strict improvement below that gap with 81,924 reference particles. This sufficient count can substantially exceed the true minimum.

These finite calculations test selected identities. They do not certify the general theorems, establish priority, or determine the distance of an arbitrary input state to the separability sets.
