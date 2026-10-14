# Attribution and transformations

This repository contains a definition-and-notation library, proposition targets and benchmark artifacts informed by public mathematical and Lean sources. Upstream authors retain their copyrights. The source-only `catalog.json` records repository URLs, immutable commits, original paths and selected declarations, together with retired archive paths and hashes. Historical fragment catalogues and upstream comparator settings remain available in the [pre-removal snapshot](https://github.com/jaumededios/AnalysisDefs/tree/83ae761546d38ee15dbbbe701925364a42c8a7c7).

Historical transformations of the removed comparator copies:

- Standalone challenges were relocated into `AnalysisDefs/`.
- Theorem and lemma proof bodies were replaced by intentional `by sorry` placeholders. Mathematical definitions, assumptions and conclusions were retained.
- Proof terms that construct data, subtypes or instances remain where needed to state the mathematics. These are supporting definitions, not imported result proofs.
- Some small examples were extracted with their concrete supporting definitions; their catalogue entries identify the source files. These extractions are not claimed to be upstream comparator certificates.
- Source-only signatures in the research reports require their original project context. They are not compiled here.

The catalogue’s `archived_sha256` values identify the final adapted files at their immutable removal snapshots; original source hashes identify upstream files before adaptation. All 55 copied paper modules were removed on 11 October 2026, first the 13 Flows files and then the remaining 42 Elliptic, Discovery and Other files. The obsolete geometry and weak-equality prototypes were also retired. These transformations and hashes describe historical files, not the installed library. We do not ship upstream Solution modules, proof libraries, build products or CI workflows. An upstream comparator configuration reproduced as metadata refers to its upstream paths, not to a runnable proof check in this repository.

`LICENSE` is Apache-2.0 for new collection material. The copies in `LICENSES/` preserve upstream license texts. The original source's license governs each adapted file; the collection does not relicense upstream code. ATLAS source code is not redistributed here; its scope and licensing limitations are discussed in the research report.

The Tau Ceti archaeology report includes attributed definition excerpts from TauCetiProject/TauCeti, copyright 2026 The Tau Ceti contributors, under Apache-2.0. Exact source pins and links appear in that report.


## Definition-only shared library and targets

The shared NSE/regularity/parabolic definitions and the new CKN proposition targets
adapt the already attributed CKN comparator, with explicit space-time coordinate
transport and integral-admissibility conditions. Heat target provenance is
recorded in `library.json` and its module docstring. The KdV target now translates
Theorem 1.8 of Xavier Friederich’s 2021 paper (arXiv:2007.01577v1); its source
version, PDF hash and interpretation are recorded in the same manifest. This
replaces the earlier M4TH travelling-wave identity. On 11 October 2026,
the thirteen `AnalysisDefs/Flows` comparator copies and their local catalogue were
deleted; CKN provenance remains pinned directly to its upstream source in
`library.json`. All remaining archive copies were subsequently deleted; the cleanup promoted no additional definitions. Their historical hashes and upstream pins remain recorded in the source catalogue. The new literature benchmark records mathematical statement
formulations from the primary sources linked in `benchmarks/papers`; its candidate
and blocked artifacts are not represented as completed formalizations or proofs.
