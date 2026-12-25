# CLAUDE.md

> SPLIT LAYOUT (2026-12-25, pilot). vk_compute is now three sibling repositories, none inside another:
> `src-vulkan-compute-engine` (engine only: CMake, cmake modules, headers, sources, shaders, LICENSE),
> `test-vulkan-compute-engine` (tests, examples, tools, benchmarks, top-level CMakeLists that builds and registers all tests),
> `doc-vulkan-compute-engine` (this one: .tex docs, manual, Lean proofs, baselines, this CLAUDE.md).
> Build and test: `cd ../test-vulkan-compute-engine && cmake --preset linux-debug && ninja -C build/linux_debug check`.
> The paths below that say `docs/`, `tests/`, `tools/`, `examples/` are the OLD single-repo paths: `docs/*` is
> now the root of this repo (`manual/`, `baseline/`, `0N_*.tex`), `proofs/` is here, `tests/ tools/ examples/` are in
> test-vulkan-compute-engine, `src/ include/ shaders/ cmake/ LICENSE` are in src-vulkan-compute-engine. Variables: `VKC_SRC_DIR`, `VKC_DOC_DIR`.
> This file lives here because the author's workflow needs it; src-vulkan-compute-engine stays minimal on purpose.

Project: **vk_compute**, a reusable general-purpose GPU compute library on Vulkan (compute only, no
graphics), written from scratch in C++ with no external libraries. Author: Nerio. Created 2026-12-16.
It is meant to be a **git submodule** of other projects. Its first consumer is `../musicAudioCreator`
(a mastering-grade audio synthesizer: a "master of infinite quality"), and it must stay flexible and
**completely efficient for every kind of project** (audio, image, video, simulation, ML inference,
FFT/convolution), not shaped around audio alone.

## Read first (in this order, before writing any code)

1. `docs/00_encargo.tex`: why this exists, and the author's own words (verbatim).
2. `docs/01_requisitos.tex`: requirements and the efficiency target per kind of use.
3. `docs/02_arquitectura.tex`: THE design (layers, memory, sync, kernels, precision, real time).
4. `docs/03_api.tex`: the public API sketch (the headers in `include/vkc/` are its skeleton).
5. `docs/04_plan_de_trabajo.tex`: milestones V0..V10 with acceptance criteria. Work in that order.
6. `docs/05_pruebas_y_medidas.tex`, `docs/06_integracion.tex`, `docs/07_lo_que_falta.tex`.
7. `docs/08_registro.tex`: the log. Append to it after every step.

## What already works (v1.0.0; V0-V10 all done)

Everything in `docs/04_plan_de_trabajo.tex` is built and tested on both GPUs of this laptop (Intel UHD, no fp64;
RTX 3050, fp64): Context/Capabilities/Advisories, Device + own allocator + staging, KernelSet/Kernel (variants, spec
constants, BDA, on-disk pipeline cache), Graph/CompiledGraph/Stream/Ticket, own 64-bit math (`shaders/include/vkc`),
`vkc_info`, `vkc_bench`, L2 blocks (`blocks::Scan/Reduce/Histogram/Fft/Convolver`), `Realtime` ring, storage
`Image`, tiled matmul, the complete C ABI (`vkc.h`, tested from plain C), and `examples/add_subdirectory`. Manual:
`docs/09_manual.tex` (Spanish) and the APA manual in English `docs/manual/` (build: `cd docs/manual && latexmk`); what is still missing and the known limits (RTX latency tail = GPU shared with the compositor, needs a >=16 ms ring; global queue priority refused without privileges;
fp64 verified on one GPU only; FFT 3.7-17x from the memory floor): manual "Limitaciones", `docs/10_investigacion.tex` and `docs/07`. Build and test:
`cmake --preset linux-debug && ninja -C build/linux_debug check` (14 tests, including `import`; the FFT test takes ~30 s in Debug).

## Rules (permanent; they come from the author)

- **License: AGPLv3 (author's msg 39).** The `LICENSE` file is the full GNU AGPL v3 text (same as Matrix_Player's).
  Every source file starts with `SPDX-License-Identifier: AGPL-3.0-only` (the literal reading of "AGPLv3"; if the
  author wants "or later", change that one tag everywhere). New files must carry it. The author wants the library
  free in the copyleft sense: anyone may use, study, change and share it, and changes must stay free.

- **Reply to the author in Spanish.** Code, comments and identifiers in English. Documentation in `.tex`
  (rendering is not needed). Explain before doing anything big.
- **Dates and times: ISO 8601, pure UTC, `YYYY-MM-DDThh:mm:ssZ`**; never `+00:00`, never a zone name.
  **Never invent a time**: take it from `date -u +%Y-%m-%dT%H:%M:%SZ` or a file's timestamp.
- **No external libraries.** The only outside things allowed are the Vulkan API headers (system package,
  needed at build time) and the system Vulkan loader (opened with `dlopen` at run time, no link-time
  dependency), and `glslc` as a build-time tool. No VMA, no volk, no SPIRV-Cross, no test framework.
  Everything else is written here. Do not lean on named third-party techniques as dependencies: derive
  and write your own.
- **Efficiency is the goal in every use case**, even where the implementation is hard. A feature that is
  convenient but costs speed in the hot path is wrong; give an escape hatch to the raw layer instead.
  Measure; do not assume. Every performance claim needs a number from `vkc_bench` or a test.
- **Be honest about hardware.** Never degrade quality silently: report capabilities and compromises as
  `Advisory` values (code + data + English text); the application decides how to show them.
- **The repository is local only. Never push and never add a remote.** (Still true.) Use `git_wrapper commit "msg"`
  instead of `git commit`. Update 2026-12-19: the author lifted the old "do not commit / do not touch other
  repositories" restriction. The repository may now be committed (by the orchestrator or the author) and improved,
  and its helper `cmake/vk_compute_optional.cmake` and the host-device import API (`vkc::import_device`) exist for
  other projects to use. It stays local: no remote, no push. `git_wrapper` has no `init`; this repo was created
  with `git init -b main`.
- **Other repositories.** `../musicAudioCreator`, `../Matrix_Player` and `../pureFrameworkLibs` are read for
  reference. Integration changes in them are described in `docs/06_integracion.tex`; consumers locate this
  library with the CMake variable `VKC_DIR` (default `${CMAKE_SOURCE_DIR}/../vk_compute`) and must still build,
  with a CPU fallback, when it is absent (see the manual, chapter "Using vk_compute from another project").
- **Document every step by default** (author's standing order): after any step, update the docs that
  changed, append to `docs/08_registro.tex` with a real UTC time, and keep `docs/` consistent with the code.
- **Never ask what is already answered**: check `docs/` first. Ask only when a decision is the author's;
  `docs/07_lo_que_falta.tex` lists the open ones.
- Use CMake with Ninja. After CMake changes run `clangd-ready ensure` (the author's tool, on the PATH).
- Linux only for now; keep platform code isolated (`src/platform/`) so Windows and Android are possible later.
- Think of a non-technical end user: ship what works, with no "run this with sudo" steps.

## Guiding principle inherited from the first consumer (indisputable)

musicAudioCreator makes a **master of infinite quality**: results must be exact where the mathematics
allows it and bounded and measured where it does not; nothing may be limited to a fixed PCM-style
tradeoff by default. In vk_compute that means: 64-bit precision paths, own double-precision math,
exact integer arithmetic where phase or time is involved, a strict (reproducible) precision mode, and
no hidden normalization, clamping or fast-math unless the caller asks.
