# Physical pagination fixture

`coarse-opening-plan.json.gz` is the first two sections of a fresh
`coarse-de-giorgi-mathlib` canonical plan generated from the frozen AnalysisDefs
corpus. It contains five unmodified declaration blocks and their matching
selection-coverage entries; later sections were removed. It is compressed with
Python's `gzip.compress(..., mtime=0)` to keep this physical fixture small and
reproducible.

The section “Reusable geometry” falls close to the bottom of page one. Its
first declaration, “Open cubes,” must stay on that page with the heading. The
earlier nested `KeepIfFits` page decision placed the heading on page one and
the declaration on page two. `test_native_pagination.py` checks the actual PDF
text using the production native renderer and LuaLaTeX.
