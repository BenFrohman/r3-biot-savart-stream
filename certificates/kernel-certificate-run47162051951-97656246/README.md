# Official CI kernel certificate: run 47162051951 on commit 97656246

`kernel-certificate-run47162051951.zip` is the GitHub Actions artifact `kernel-certificate`
(artifact id 15754351360) from the push run of the workflow "Kernel certificate":

- Run: https://github.com/BenFrohman/r3-biot-savart-stream/actions/runs/47162051951 (conclusion: success)
- Commit: 9765624642fc5decd84ba039358661c0b98c4dc3 (main, "Merge pull request #3 from BenFrohman/ga50-ci-layout")
- Run date: 2026-12-03 11:24 CT (17:24 UTC)
- Artifact expires on GitHub: 2027-03-03
- Zip SHA-256: f12adb3f783742ed5e9e11b92351f1552ff59239ad23639792c5ef9b23aa2d33

The zip is committed byte-for-byte as GitHub produced it (downloaded from the artifact API; its
members were checked against `gh run download` of the same artifact). The Lean sources, lakefile,
lake-manifest.json and lean-toolchain at 97656246 are identical to those on `main` when this file was added.

Contents (8 files, unmodified; SHA-256 of each in `SHA256SUMS.txt`):
KernelCertificateAudit.lean, axioms.raw.txt, axioms.txt, build.log, environment.txt, leanchecker.txt, modules.txt, sorry-scan.txt.

Result lines, quoted from the files:
- environment.txt: `lean-toolchain: leanprover/lean4:v4.30.0-rc1`
- build.log: `Build completed successfully (8269 jobs).`
- sorry-scan.txt: `RESULT: 0 hits`
- axioms.txt: `AUDIT PASS: 62 theorems in 4 modules depend only on propext, Classical.choice, Quot.sound (or on no axioms)`
- leanchecker.txt: `RESULT: 5 of 5 modules replayed through the kernel, 0 failures`

Why a zip and not the extracted files: the artifact's generated `KernelCertificateAudit.lean`
has no module header and is not a built module, so committing it extracted would put an
unbuilt `.lean` file in the tree. The zip keeps every artifact file exactly as CI produced it.

The older certificate files elsewhere in certificates/ (run 43937843288) are unchanged and kept as history.
