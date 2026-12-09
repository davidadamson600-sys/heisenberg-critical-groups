# Release history

## v1.0.0

Initial public-release package for the experiment conducted 8–9 December 2026.

- Preserved the mathematical content of all nine numbered manuscript pages and added an introductory page with the abstract, AI disclosure, prior work and reading guide.
- Preserved the original proof modules, finite certificates, axiom list, toolchain and dependency pins. Changed only the Lake package version from 0.1.0 to 1.0.0 in its configuration.
- Added `verification/Manuscript.lean` to reconstruct the graph matrix and verify the compact integer formulas. Added a compiled-dependency check, source and pin checks, and independent arithmetic examples.
- Rebuilt the project from an empty project build directory, re-elaborated the main file, repeated the axiom audit and ran kernel replay. The [verification record](verification/README.md) separates these results from hosted CI.
- Recast the preliminary literature review for a public audience, replaced an institutional manuscript link with the related journal DOI, retained the 2002 manuscript reference and removed private working metadata. Set both PDFs in black on white and removed embedded attachments and prior file revisions. Both documents disclose the use of artificial intelligence in the text.
- Added reproducible installation instructions, a read-only CI workflow, project-based citation metadata, open licensing terms and content hashes.

No mathematical correction to the classification or its Lean proof was needed in this review. The formal proof uses a different route for some intermediate steps. See [the correspondence notes](paper/notes.md).
