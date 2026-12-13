# Redactions and publication edits

Numerical values, seeds, timings, rational bounds and recorded source fingerprints are retained. Local location identifiers were replaced as follows.

| File | Identifying material | Occurrences / action | Replacement |
|---|---|---|---|
| `lean/EMLExt/PhaseSeed.lean` | Historical internal project reference | 1 comment | Statement of the exponential-series remainder. |
| `original_runs/original_python/experiment/PROTOCOL.md` | historical workspace and execution notes | 3 local paths; 1 host name; historical protocol rewritten | Current uncapped-evaluation protocol and relative commands. |
| `original_runs/experiment_v2/SUMMARY.md` | local path | 1 | experiment_v2/raw |
| `original_runs/experiment_v2/analysis_metadata.json` | local path | 1 | experiment_v2/raw |
| `original_runs/experiment_v2/run_all.log` | local path | 21 | relative-source |

The warning log retains warning messages and line numbers; its local filename prefixes use `relative-source`. The original experiment protocol's workspace and execution discussion was replaced by the current protocol. Historical draft commentary in the Bernstein README and obsolete root-count metadata were removed. Publication vocabulary and the package name were updated consistently in source files, archive filenames, JSON keys, CSV headers and proof declarations. The large Python test fixture moved into the archive. The data README records the omitted raw arrays.

The archive excludes internal material, build caches, dependency copies and version-control directories. Archive member ownership fields are empty, with numeric owner and group zero and fixed timestamps. The PNG contains image dimensions, resolution and its plotting-library label.

The final scan reads every shipped file, every extracted archive member, each NPZ member and decoded NumPy string array. It found no local paths, host names, local account names, email addresses, assistant infrastructure identifiers or disallowed terminology. It also found no version-control directories or internal-material directories.
