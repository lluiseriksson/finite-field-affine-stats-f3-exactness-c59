# Complete All-Dimension $\mathbb{F}_3$ Subspace-Hitting Exactness, Coupled Line-Partition Duality, and Universal Thresholds $\frac{79}{125 q^2}$

**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden — `editor@airr.science`)  
**AIRR.SCIENCE Record:** [`ARR-2026-N0FKTJN582QZF6KP`](https://airr.science/papers/ARR-2026-N0FKTJN582QZF6KP/)  
**License:** Code & Lean 4 formalization under **MIT**; manuscript (`paper.tex` / `paper.pdf`) under **CC-BY-4.0**.

---

## Main Results

1. **Complete All-Dimension $\mathbb{F}_3$ Subspace-Hitting Exactness ($\forall d \ge 2$):**
   $$\lambda^*_3(d, 1) = c_3(d, 0) = \prod_{j=1}^{d} (1 - 3^{-j}) \qquad \text{for every } d \ge 2.$$
   Combined with prior all-dimension resolutions for $q = 5$ (`ARR-2026-205YJZQ4C29RNABR`) and $q \ge 7$ (`ARR-2026-15RDBS4NMR8XE9M1`), exactness $\lambda^*_q(d, 1) = c_q(d, 0)$ now holds **unconditionally for every prime power $q \ge 3$ with $q \neq 4$ and every dimension $d \ge 2$**, leaving $\mathbb{F}_4$ as the sole remaining open finite field.

2. **Sharpened $\mathbb{F}_4$ Records & Universal Normalized Drop Corollaries ($\forall q \ge 3$):**
   - $\lambda^*_4(2, 1) \le \frac{1421}{2000}$ ($84.3\%$ gap closure to $\frac{45}{64}$, $q^2\cdot\mathrm{drop} = \frac{79}{125} > \frac{5}{8}$);
   - $\lambda^*_4(3, 1) \le \frac{88}{125}$ ($79.5\%$ gap closure to $\frac{2835}{4096}$, $q^2\cdot\mathrm{drop} = \frac{92}{125}$);
   - $\sup_{d \ge 4} \lambda^*_4(d, 1) \le \frac{281}{400}$ ($78.4\%$ closure to $c_4(4,0)$, $q^2\cdot\mathrm{drop} = \frac{19}{25} > \frac{3}{4}$);
   - **Universal floors ($\forall q \ge 3$):**
     - $d \ge 2$: $\lambda^*_q(d, 1) \le \frac{q-1}{q} - \frac{79}{125 q^2}$ (beats $\frac{5}{8 q^2}$);
     - $d \ge 3$: $\lambda^*_q(d, 1) \le \frac{q-1}{q} - \frac{92}{125 q^2}$;
     - $d \ge 4$: $\lambda^*_q(d, 1) \le \frac{q-1}{q} - \frac{19}{25 q^2}$ (beats $\frac{3}{4 q^2}$).

3. **Coupled $(a, L_{\mathrm{in}}, L_{\mathrm{tr}})$ Line-Partition Duality & Common-$m_2(d)$ Moment Coupling:**
   - **638** exact rational Farkas infeasibility certificates inductively certifying sharp $L_{\max}^{\mathrm{ind}}(q, k)$ (e.g., $L_{\max}(3, 10) = 12$, $L_{\max}(3, 11) = 13$, $L_{\max}(4, 14) = 11$);
   - **2,033** exact rational coupled dual certificates automatically certifying extremal hitting collapse ($p_1(8,8) = p_1(9,12) = 0$ in $\mathbb{F}_3$; $p_1(14,11) = p_1(15,15) = p_1(16,20) = 0$ in $\mathbb{F}_4$ for all $d \ge 2$);
   - **38** Common-$m_2(d)$ Coupled Pure-Cubic Bernstein intervals across all 8 branches (`3_2`, `3_3`, `3_4`, `3_5`, `3_6p`, `4_2`, `4_3`, `4_4p`) + $Z$-rescaled Subcase 2b.

---

## Dual Independent Machine Verification

### 1. Dual Standalone Zero-Float Stdlib Python Suites (AST-Audited)
```bash
python3 verify_zero_float.py
python3 verify_independent.py
```
Both scripts enforce strict AST rejection of all floating-point literals and `float()` calls, verify the SHA-256 checksum of `c59_certs.json` (`5ca94dc7bde6bb8f7c66ca89e7c6a3a75a89b9e20db2a33751b1199e90cdbf81`), and independently verify every stability branch, exhaustive $\bar{C}_3 = 1$ ($512$ subsets) and $\bar{C}_4 = 8/9$ ($65{,}536$ subsets), Euler $N=12$ tails, $\mathrm{AG}(2..8, 3)$ and $\mathrm{AG}(2..6, 4)$ spectra, 13 higher-dim 2D fiber duals, 44 $\nu = 0$ partition duals, 638 Farkas certificates, 2,033 coupled duals, and 38 Common-$m_2(d)$ cubic Bernsteins.

### 2. Zero-Dependency Lean 4.31.0 Kernel Formalization (`Lean4/`)
```bash
cd Lean4
lake build
lake env lean AuditAxioms.lean
```
All 11 Init-only modules compile cleanly with **0 `sorry`**, **0 `Classical.choice`**, and **0 `Lean.ofReduceBool`** (only `[]`, `[propext]`, or `[propext, Quot.sound]`).

---

## Repository Layout
- `paper.tex` / `paper.pdf`: Self-contained A4 manuscript with full Appendix A certificate tables.
- `c59_certs.json`: Exact rational archive of all 638 Farkas certificates, 2,033 coupled duals, and 38 cubic Bernstein pieces.
- `verify_zero_float.py` & `verify_independent.py`: Dual standalone AST-audited zero-float stdlib Python verifiers.
- `Lean4/`: Zero-dependency Lean 4.31.0 formalization (`FiniteFieldAffineStatsF3ExactnessC59`) and `AuditAxioms.lean`.
- `generate_figures.py` & `fig_c59_frontier.pdf`: Reproducible 3-panel publication figure.
