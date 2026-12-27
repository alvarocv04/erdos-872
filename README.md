# Erdős Problem #872 — Unconditional Lean 4 Disproof of Part (i)

An independent, elementary proof and **100% unconditional Lean 4 + Mathlib (`v4.34.1`) formalization** that the minimax length $L(n)$ of the Erdős primitive-set saturation game on $\{2, \dots, n\}$ (Prolonger moving first) satisfies
$$L(n) = o(n).$$

This directly refutes **Erdős Problem #872, Part (i)** (`FormalConjectures.Erdos872.erdos_872.parts.i`) and immediately implies **Part (ii)** (`FormalConjectures.Erdos872.erdos_872.parts.ii`).

> Public review on Erdős Problem a Day: [`https://erdosproblemaday.com/submission/nuzr38`](https://erdosproblemaday.com/submission/nuzr38) (verdict: **`VERIFIED`** — rebuilt 8,930 jobs, bridged verbatim to `Formal Conjectures`, passed 2 tamper tests).

## Priority Attribution & Related Formalizations

- **Om Buddhdev** (`sensho.xyz`) first announced the proof that $L(n) = o(n)$ in July 2026 (originally with a Lean 4 formalization that took an analytic density lemma as an input hypothesis), and subsequently published a full unconditional, Palomar-registered Lean 4 formalization with stronger quantitative polylogarithmic upper bounds (`L_log_power`) and lower bounds in [`google-deepmind/formal-conjectures` PR #10817](https://github.com/google-deepmind/formal-conjectures/pull/10817) ([`PALOMAR-2026-12-19-000072`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000072&version=1), December 19, 2026).
- **Mira Leung** also published an unconditional inline Lean 4 formalization of the disproof of `erdos_872.parts.i` in [`google-deepmind/formal-conjectures` PR #8872](https://github.com/google-deepmind/formal-conjectures/pull/8872) (December 2026).

Our contribution is an **independent, elementary multi-scale rough-fiber proof** of $L(n) = o(n)$ and a **self-contained, 100% unconditional Lean 4.34.1 formalization** (4,569 lines, integral-free analytic density lemma, memoryless priority strategy, zero `sorry`, `[propext, Classical.choice, Quot.sound]` only), verified directly against `google-deepmind/formal-conjectures` commit `daa7111`.

**What our rough-fiber route offers compared to PRs #8872 and #10817:**
- It cleanly **decouples the game-theoretic reduction from the analytic density step**: `GameEngine.lean` + `RoughFibers.lean` reduce $L(n) = o(n)$ purely to a finite multi-scale cover (`exists_multiscale_cover`), while `DensityLemma.lean` supplies a self-contained, integral-free elementary Mertens lower bound and smooth-part Markov tail with no external analytic dependencies.
- We do **not** claim stronger asymptotic rates than PR #10817 (`L_log_power` in Om Buddhdev's Palomar-registered proof gives sharper quantitative polylogarithmic bounds).

## Main Theorems

In [`Erdos872/MainProof.lean`](Erdos872/MainProof.lean):

```lean
theorem erdos_872_o_n :
    ∀ ε > (0 : ℝ), ∀ᶠ n in Filter.atTop, (L n : ℝ) < ε * (n : ℝ)

theorem erdos_872_parts_i_disproof :
    ¬ (∃ ε > (0 : ℝ), ∀ᶠ n in Filter.atTop, (L n : ℝ) ≥ ε * (n : ℝ))

theorem erdos_872_parts_ii :
    ¬ ∀ ε > (0 : ℝ), ∀ᶠ n in Filter.atTop, (L n : ℝ) ≥ (1 - ε) * (n : ℝ) / 2

lemma L_two : L 2 = 1
```

## Repository Structure

| File | Lines | Description |
| --- | ---: | --- |
| `Erdos872.lean` | 5 | Root module importing all submodules |
| `Erdos872/Statement.lean` | 103 | Exact game definitions (`IsPrimitive`, `GamePos`, `legalMoves`, `applyMove`, `startPos`, `gameValueAux`, `gameLength`, `L`) copied verbatim from `google-deepmind/formal-conjectures` |
| `Erdos872/GameEngine.lean` | 737 | Strategy upper-bound bridge (`L_le_of_strategy`), `Fiber`, `priorityStrategy`, `phase_majorization` |
| `Erdos872/RoughFibers.lean` | 742 | `smoothPart`, `roughPart`, `nextPrime`, `oddPart`, dyadic chain bound, disjoint `multiScaleFibers`, `scaleFiber` |
| `Erdos872/DensityLemma.lean` | 1,734 | Elementary integral-free Mertens lower bound, vanishing prime Euler product, periodic coprime counting, smooth-part Markov tail, `single_scale_step`, `exists_multiscale_cover` |
| `Erdos872/MainProof.lean` | 1,248 | Bottom-up specs, top-down nested hierarchy, parent-child weight decay, 4-bucket bound, `erdos_872_o_n`, `erdos_872_parts_i_disproof`, `erdos_872_parts_ii`, `L_two` |
| `reference_872.lean` | 215 | Verbatim snapshot of `FormalConjectures/ErdosProblems/872.lean` |
| `REPORT.md` | — | Readable mathematical exposition, correspondence table, and limitations |

Total formalization: **4,569 lines** of Lean 4, **0 `sorry`**, **0 custom axioms**, **0 `native_decide`**, **0 warnings**.

## Verification

### 1. Local build & axiom audit

Requires `elan` / Lean `leanprover/lean4:v4.34.1`:

```bash
lake exe cache get
lake build
lake env lean --stdin << 'EOF'
import Erdos872
#print axioms Erdos872.erdos_872_o_n
#print axioms Erdos872.erdos_872_parts_i_disproof
#print axioms Erdos872.erdos_872_parts_ii
#print axioms Erdos872.L_two
EOF
```

Observed output:
- `Build completed successfully (8930 jobs).` (0 errors, 0 warnings)
- All 4 theorems depend only on `[propext, Classical.choice, Quot.sound]`.
- Hygiene grep for `sorry`, `admit`, `axiom`, `opaque`, `partial`, `unsafe`, `implemented_by`, `extern`, `native_decide`, `set_option` returns **0 code hits** (only the docstring note in `Erdos872/MainProof.lean`).

### 2. Direct replay against upstream `google-deepmind/formal-conjectures`

Verified directly against `https://github.com/google-deepmind/formal-conjectures` at commit `daa7111b30e488af33b96f5d0b11922a2a83d446` (`FormalConjectures/ErdosProblems/872.lean`, byte-for-byte identical to `reference_872.lean`):

- Copied `GameEngine.lean`, `RoughFibers.lean`, `DensityLemma.lean`, and `MainProof.lean` into a temporary checkout of `formal-conjectures` with **only the import line** changed from `import Erdos872.Statement` to `import FormalConjectures.ErdosProblems.«872»`.
- Checked all three target types directly against upstream `Erdos872.L`:
  - `upstream_o_n` → `[propext, Classical.choice, Quot.sound]`
  - `upstream_disproof_parts_i` → `[propext, Classical.choice, Quot.sound]`
  - `upstream_proof_parts_ii` → `[propext, Classical.choice, Quot.sound]`
- Result: `Build completed successfully (9224 jobs).` (exit code 0, zero code changes needed).

## AI Assistance & Review Disclosure

This proof and Lean 4 formalization were developed with AI assistance and verified mechanically by the Lean 4.34.1 kernel using only the standard axioms `[propext, Classical.choice, Quot.sound]`. Independent human mathematical review of the exposition and proof structure has not yet been performed and is warmly welcomed.
