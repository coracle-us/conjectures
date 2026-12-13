# What Did We Actually Verify? A Self-Audit of AI-Assisted Mathematical Releases

Jon McBee · 13 December 2026 · v1 · Unrefereed preprint

[Paper](paper.pdf) · [Erratum v1](erratum-v1.pdf) · [Supplement](supplement.pdf) · [Claim-by-claim verification](VERIFICATION.md) · [Source pins](evidence/sources.json)

Two edits each make the original program reject a subgroup list. Together they preserve the expected order and make the program accept a list missing a conjugacy class. The supplied catalogue itself is complete. A separate error in the article concerns which object a complex conjugation acts on. The values 79 and 83 disprove the printed equality. Both satisfy the proposed inequality.

The [original record](https://doi.org/10.5281/zenodo.25070492) stays intact. The erratum is a separate document in this release. These are selected examples from one program. They cannot estimate error rates, the impact of AI or the effectiveness of review.

## Reproduce from this directory

The source ZIP contains this entire directory. Start at its root after extraction or at the directory containing this README in a clean Git checkout. All Python commands use the standard library with assertions enabled. The reference run used CPython 3.14.6 on macOS. Use a POSIX system with Python 3.12 or newer. No repository history, account, model calls or credentials are needed.

### 1. Offline checks

```sh
shasum -a 256 -c SHA256SUMS
python3 -I -S -B evidence/reproduce.py
python3 -I -S -B check_review.py
```

Linux users can substitute `sha256sum -c SHA256SUMS`. The manifest covers all files in this directory except itself. It identifies bytes and does not authenticate the author.

The first Python command **recomputes** group closure, conjugacy, extension coverage, the four input hashes, recoding, character examples, index directions and arithmetic from the compact data. It **compares saved classifications** of the deposited verifier with [fixtures.json](evidence/fixtures.json). It never executes that verifier. The final line confirms this distinction. The second command runs the reviewer's two separate implementations in a temporary directory. Its census starts from the trivial group without the catalogue. The reviewer's matrix calculation also sums all 5,040 permutation products.

| Original bits | Generated order | Transpositions | Deposited full program | New census | Distinct classes in reviewer calculation |
|---|---:|---:|---|---|---:|
| 00 | 8 | 2 | Accept | Complete | 96 |
| 01 | 16 | 3 | Reject, line 145 | Wrong order | 95 |
| 10 | 16 | 3 | Reject, line 145 | Wrong order | 95 |
| 11 | 8 | 0 | Accept | Duplicate at row 61 | 95 |

Expected original totals are 11,300 subgroups in 96 classes, seven transitive classes and 679 internal classes summed over representatives. Each changed input represents only 10,985 distinct subgroups. The two character values and permanent are 79, 83 and 119. On the transpose they are 83, 79 and 119.

### 2. Fetch and run the actual archived software

```sh
python3 -I -S -B evidence/fetch.py cache --central
unzip -p cache/zip-p14 verify_lieb7_all.py
unzip -p cache/zip-p14 verify_lieb7_intransitive.py
```

The first command needs curl and network access. It checks eight public inputs including the three PDFs and the [original program ZIP](https://zenodo.org/records/25070492/files/mcbee-2026-lieb-order-7-supplement.zip). If a server is unavailable, a byte-identical file under the indicated cache key is accepted. Never replace a pin to accommodate a changed download. Inspect the two programs before executing them. Use a disposable environment without credentials, with networking disabled after retrieval. Python isolated mode limits imports and does not provide OS isolation.

```sh
python3 -I -S -B evidence/reproduce.py --run cache/zip-p14
```

Allow several minutes. This explicitly runs the **complete unmodified archived program four times**, followed by the original intransitive stage on four recoded lists. It verifies the source archive, scripts, input hashes, byte offsets and exit classifications, including the order assertion and final success marker. A mismatch or unexpected failure stops the run. Each subprocess has a timeout. Expect the last two lines below.

```text
PASS full runs 00 accept, 01 reject (145), 10 reject (145), 11 accept
PASS recoded stage in coordinate order 00,01,10,11: accept,reject,accept,reject
```

The second line uses the **new** coordinates. The paper's second table on page 2 orders the columns by **old** coordinates. To inspect the exact original-layout files independently, run `python3 -I -S -B evidence/reproduce.py --write-inputs inputs` with a new directory name. Compare the four hashes to [fixtures.json](evidence/fixtures.json). File 00 is byte-identical to the archive's s7_lattice.json.

### 3. Optional full source and supplement checks

```sh
python3 -I -S -B evidence/fetch.py cache
python3 -I -S -B evidence/reproduce.py --sources cache --pdf
python3 -I -S -B evidence/tails.py cache
```

These recover all 109 public input paths, including those already cached. The source pass verifies all SHA-256s, re-extracts the data and compares it with [data.json](evidence/data.json). It does not run the archived software. The PDF option requires Poppler's pdftotext. Omit that option if unavailable. Inspect the bars in Lemma 2.1(2) on page 3 and Theorem 5.2 on page 7 visually in doi-p14, git-p14 and hex-p14. Text extraction alone is insufficient.

The final command checks all 20,000 proposed periods and preperiods from the pinned grid. Expect digest `386825116788b6555cd0a099220e7a394b8cdab6e3d4184bafa55e820348e8dc` of ASCII lines giving f, d, k, p and shift T in lexicographic (f,d) order, single spaces and LF endings.

### 4. Rebuild the PDFs

```sh
python3 -I -S -B build.py --out rebuilt
```

The editable inputs are [paper.tex](paper.tex), [erratum-v1.tex](erratum-v1.tex), [supplement.tex](supplement.tex) and [layout.tex](layout.tex). Tectonic 0.17.0 with its cached TeX resources produced the reference PDFs. Tectonic may download resources on first use. Add `--offline` with an already populated cache. The script sets SOURCE_DATE_EPOCH to 1797163200, uses deterministic mode and checks every rebuilt PDF against this release. Use a fresh output directory. A changed font or TeX resource can change bytes even with the same engine. Treat differences as a reason to inspect the build. The check never overwrites the originals.

## Authorship, review and reuse

Jon McBee directed the project and takes responsibility for the article. OpenAI Codex generated text, mathematical arguments and code, and ran calculations. Two additional Codex agents performed different checks as described in [VERIFICATION.md](VERIFICATION.md). There is no claim of independent human review or of a Lean kernel run.

© 2026 Jon McBee. The articles, TeX, explanatory text and original data in this release are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The Python code and reused MIT-licensed catalogue material are covered by the [MIT notice](evidence/SOURCE-LICENSE.txt). Catalogue bytes match the [source revision](https://github.com/coracle-us/conjectures/tree/09d03b9166ec3e972801859ce1be6bd549fa67f4/preprints/14-lieb-permanental-dominance-order-7). Modified examples are generated for this audit. Original third-party articles, archives and formal sources are linked by URL and digest and retain their own terms.
