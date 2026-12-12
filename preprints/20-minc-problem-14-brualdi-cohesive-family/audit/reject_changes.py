"""Negative controls for both outer verifiers, using only temporary copies."""
import contextlib
from fractions import Fraction
import io
import json
from pathlib import Path
import sys
import tempfile

import independent_outer
here = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(here/"verify"))
import outer

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def trials():
    def corrupted(doc):
        doc["blocks"][0]["squares"][0][0] += 10**18

    def half_radius(doc):
        doc["radius"][1] *= 2

    def missing_term(doc):
        doc["blocks"][0]["squares"][1].pop()

    def wrong_label(doc):
        doc["blocks"][0]["flags"][1][0][1] = 3

    def invalid_weight(doc):
        doc["blocks"][1]["weight"][0][0] = 2

    def wrong_denominator(doc):
        doc["denominator"] = 0

    def boolean(doc):
        doc["blocks"][0]["squares"][0][0] = True

    def no_certificates(doc):
        doc["blocks"].clear()

    yield from (corrupted, half_radius, missing_term, wrong_label, invalid_weight,
                wrong_denominator, boolean, no_certificates)


def expect_failure(f):
    try:
        with contextlib.redirect_stdout(io.StringIO()):
            f()
    except (ValueError, AssertionError):
        return
    raise RuntimeError("Unexpected acceptance of a modified certificate")


if __name__ == "__main__":
    n = 4
    source = (here/"certs"/"outer4.json").read_text()
    with tempfile.TemporaryDirectory() as directory:
        folder = Path(directory)
        path = folder/"outer4.json"
        for perturb in trials():
            data = json.loads(source)
            perturb(data)
            path.write_text(json.dumps(data))
            expect_failure(lambda: outer.certified(n, folder))
            expect_failure(lambda: independent_outer.check(path, n, Fraction(543, 1000)))
            print("Both verifiers rejected", perturb.__name__)

