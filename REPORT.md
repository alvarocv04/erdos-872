# Mathematical Report — Unconditional Disproof of Erdős Problem #872, Part (i)

## 1. Problem Statement

On the set $\{2, \dots, n\}$, two players (**Prolonger** and **Shortener**) alternately pick unused integers while maintaining a **primitive** subset $A \subseteq \{2, \dots, n\}$ (no element of $A$ divides another distinct element of $A$). The game ends when $A$ is a maximal primitive subset. Under the Prolonger-first convention used in `google-deepmind/formal-conjectures`, $L(n)$ denotes the minimax final cardinality $|A|$ (Prolonger maximizes, Shortener minimizes).

- **Part (i) (weak form, open in `formal-conjectures`):** Does there exist $\varepsilon > 0$ such that $L(n) \ge \varepsilon n$ for all sufficiently large $n$?
- **Part (ii) (strong form, solved via $23/48$ upper bound):** Is it true that for every $\varepsilon > 0$, $L(n) \ge (1 - \varepsilon) n / 2$ for all sufficiently large $n$?

We prove unconditionally inside Lean 4 + Mathlib (`v4.34.1`) that
$$L(n) = o(n), \quad\text{i.e.,}\quad \forall \varepsilon > 0,\; \forall^\infty n,\; (L(n) : \mathbb{R}) < \varepsilon n,$$
which directly refutes Part (i) and immediately implies Part (ii) (taking $\varepsilon = 1/2$ and comparing with $L(n) < n/4$).

---

## 2. Priority Attribution & Related Formalizations

- **Om Buddhdev** (`sensho.xyz`) first announced the proof that $L(n) = o(n)$ in July 2026 (initially via a quotient-cone recursion theorem whose Lean 4 formalization left an analytic density lemma as an input hypothesis), and subsequently published a full unconditional, Palomar-registered Lean 4 formalization with stronger quantitative polylogarithmic upper bounds (`L_log_power`) and lower bounds in [`google-deepmind/formal-conjectures` PR #10817](https://github.com/google-deepmind/formal-conjectures/pull/10817) ([`PALOMAR-2026-12-19-000072`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000072&version=1), December 19, 2026).
- **Mira Leung** also published an unconditional inline Lean 4 formalization of `erdos_872.parts.i` in [`google-deepmind/formal-conjectures` PR #8872](https://github.com/google-deepmind/formal-conjectures/pull/8872) (December 2026).

The contribution of this repository is:
1. An **independent, elementary multi-scale rough-fiber proof** of $L(n) = o(n)$ using a memoryless priority strategy.
2. A **self-contained, 100% unconditional Lean 4 formalization** (4,569 lines), including an integral-free proof of the required analytic density lemma directly inside Lean (`[propext, Classical.choice, Quot.sound]` only, zero `sorry`, zero custom axioms, zero `native_decide`).

---

## 3. Overview of the Proof

### 3.1. Upward-Closed Fibers and Priority Strategy (`Erdos872/GameEngine.lean`)

A **fiber** $F$ of $\{2, \dots, n\}$ consists of a root $u \in \{2, \dots, n\}$, an upward-closed divisibility set
$$F.\mathrm{elems} = \{u d : 1 \le d \le \lfloor n/u \rfloor\} \subseteq \{2, \dots, n\},$$
and a weight $w(F) \in \mathbb{N}$. A fiber is **killed** by a terminal primitive set $A$ if some $a \in A$ divides $u$; in that case, by primitivity, $|A \cap F.\mathrm{elems}| \le 1$ (`Fiber.card_inter_le_one_of_killed`).

Given a priority list of roots `earlier ++ F.map root ++ later`, Shortener's memoryless strategy `priorityStrategy` plays the first legal element in the list (or an arbitrary legal move if none is legal). For any pairwise disjoint list $F$ sorted by non-increasing weight, with $w(f) \le W$ for all $f \in F$ and no earlier root divisible by any root of $F$, the **phase majorization lemma** (`phase_majorization`) proves:
$$\sum_{f \in \mathrm{surv}(F)} w(f) \;\le\; (1 + |\mathrm{earlier}|) W + \sum_{f \in \mathrm{played}(F)} w(f).$$

*Proof idea:* Every surviving fiber $f$ is first hit by Prolonger at some even move. Either the preceding odd move by Shortener played an element of `earlier` (at most $|\mathrm{earlier}|$ times), or it was the very first move (`0` preceding moves, at most $1$ time), or it played the root of some earlier fiber $g \in F$ with $w(g) \ge w(f)$ (injectively, since Shortener's moves are distinct).

### 3.2. Rough Fibers and Dyadic Bound (`Erdos872/RoughFibers.lean`)

For a prime threshold $P$ and $x \ge 1$, factor $x = s_P(x) \cdot r_P(x)$ where $s_P(x)$ (`smoothPart P x`) holds all prime factors $\le P$ and $r_P(x)$ (`roughPart P x`) holds all prime factors $> P$. Let $q(P)$ (`nextPrime P`) be the least prime strictly greater than $P$.

- **Dyadic chain bound** (`card_primitive_inter_roughFiber_le`): If $u$ is odd and $A$ is primitive, then the map $x \mapsto \mathrm{oddPart}(x)$ is injective on $A$ and sends $A \cap \{u d : 1 \le d \le m\}$ into $\{u d' : 1 \le d' \le m,\; d' \text{ odd}\}$. Hence
  $$|A \cap F(u)| \le \left\lfloor \frac{\lfloor n/u \rfloor + 1}{2} \right\rfloor =: w(F(u)).$$
- **Multi-scale rough fibers** (`multiScaleFibers`): Given strictly increasing primes $P_1 < \dots < P_M$ (all $\ge 2$) and a minimum fiber size $K_{\min} \ge 1$, keep each pair $(j, u)$ with $u \in [2, n]$ such that:
  1. $u K_{\min} \le n$ (fiber cardinality $\ge K_{\min}$),
  2. $u$ is $P_j$-rough ($r_{P_j}(u) = u$),
  3. $n < u \cdot q(P_j)$ (scale $j$ is active on $u$), and
  4. for every $\ell > j$, $r_{P_\ell}(u) \cdot q(P_\ell) \le n$ (scale $j$ is the largest active scale).

  For any $x \in F(u)$, every cofactor $d = x / u$ satisfies $d < q(P_j)$, so $r_{P_j}(x) = u$ and no larger scale $\ell > j$ is active on $x$. Hence the index $j$ and root $u$ are uniquely determined by $x$ (`roughFiber_unique_owner`), making all kept fibers **pairwise disjoint**, with **odd roots** (`multiScaleFibers_odd_roots`), **weights bounded by** $\max_j q(P_j)$ (`multiScaleFibers_weight_le`), and total count at most $n / K_{\min}$ (`multiScaleFibers_length_mul_le`).
- **Scaling** (`scaleFiber`): Any fiber of $\{2, \dots, \lfloor n/u \rfloor\}$ scales by $u$ into a sub-fiber of $F(u)$ inside $\{2, \dots, n\}$, preserving disjointness, oddness of roots, and exact cardinality/weight formulas (via $\lfloor \lfloor n/u \rfloor / v \rfloor = \lfloor n / (u v) \rfloor$).

### 3.3. Unconditional Multi-Scale Density Lemma (`Erdos872/DensityLemma.lean`)

The entire analytic proof is elementary, **integral-free**, and avoids Euler–Mascheroni constants:

1. **Chebyshev–Mertens upper bound** (`sum_log_div_prime_le`): From $\lfloor n / p \rfloor \le v_p(n!)$ (proved via `padicValNat_mul_div_factorial` and `padicValNat_factorial_mul`), we get $\prod_{p \le n} p^{\lfloor n/p \rfloor} \mid n! \le n^n$. Taking logs and applying Mathlib's `Chebyshev.theta_le_log4_mul_x` ($\theta(n) \le (\log 4) n$) gives
   $$\sum_{p \le n} \frac{\log p}{p} \le \log n + \log 4 \qquad (n \ge 1).$$
2. **Mertens lower bound** (`prod_one_sub_inv_prime_ge`): Discrete summation by parts on $S(k) = \sum_{p \le k} \frac{\log p}{p}$ combined with $1 - \frac{\log k}{\log(k+1)} \le \log\log(k+1) - \log\log k$ telescopes to $\sum_{p \le y} \frac{1}{p} \le \log\log y + C_1$. Together with $1 - t \ge e^{-t - t^2}$ on $[0, 1/2]$ (proved by monotonicity of $(1 - t)e^{t+t^2}$) and $\sum_{p \ge 3} p^{-2} \le \sum_{k=3}^y (\frac{1}{k-1} - \frac{1}{k}) \le \frac{1}{2}$, we obtain an explicit $c_0 > 0$ such that
   $$\prod_{p \le y} \left(1 - \frac{1}{p}\right) \ge \frac{c_0}{\log y} \qquad (y \ge 3).$$
3. **Vanishing Euler product** (`exists_prime_prod_lt`): From $1 - t \le e^{-t}$ and Mathlib's `not_summable_one_div_on_primes`, for every $\varepsilon > 0$ there is a prime $P \ge 3$ with $\prod_{p \le P} (1 - 1/p) < \varepsilon$.
4. **Periodic coprime counting** (`card_coprime_block`, `card_coprime_Icc_bounds`, `card_coprime_Ioc_ge`, `sum_inv_coprime_ge`): For $Q = \mathrm{primorial}(z)$, each block $[j Q + 1, (j + 1) Q]$ contains exactly $\varphi(Q)$ numbers coprime to $Q$. Thus $\#\{d \in [1, X] : \gcd(d, Q) = 1\} = \frac{\varphi(Q)}{Q} X \pm Q$, and block minimums telescope via $\log(1 + 1/m) \le 1/m$ to give
   $$\sum_{\substack{1 \le d \le D \\ \gcd(d, Q) = 1}} \frac{1}{d} \ge \frac{\varphi(Q)}{Q} \log\left(\left\lfloor \frac{D}{Q} \right\rfloor + 1\right).$$
5. **Smooth-part Markov tail** (`exists_smoothPart_tail_bound`): From $(p - 1) v_p(n!) \le n$ (strong induction via `padicValNat_mul_div_factorial`), $\sum_{x=1}^n \log s_z(x) \le n \sum_{p \le z} \frac{\log p}{p - 1}$. By Markov's inequality, for every $z, \eta > 0$, there exists $S_0$ such that $\#\{x \le n : s_z(x) > S_0\} \le \eta n$ for **all** $n$.
6. **Single-scale capture** (`slice_cap_lower`, `single_scale_step`): Let $B(\mathrm{Ps}) = \{x \in [1, n] : \forall P \in \mathrm{Ps},\; r_P(x) q(P) \le n\}$, and let $z = \max \mathrm{Ps}$, $Q_z = \mathrm{primorial}(z)$, $N_z = q(z)$. Partition $B(\mathrm{Ps})$ by $s = s_z(x)$; the tail $s > S_0$ has size $\le \eta n$. For each $z$-smooth $s \le S_0$, let $X_s \le \lfloor n/s \rfloor$ be the maximum integer $m$ such that $r_P(s) \cdot m \cdot q(P) \le n$ for all $P \in \mathrm{Ps}$. Then:
   - The $s$-slice of $B(\mathrm{Ps})$ injects via $r_z$ into $\{m \le X_s : \gcd(m, Q_z) = 1\}$, giving size $\le \frac{\varphi(Q_z)}{Q_z} X_s + Q_z$.
   - Choosing prime $y \ge \max(z + 1, (8 S_0 Q_z N_z)^2)$ and setting $D_s = \lfloor y / (4 N_z s) \rfloor$, every triple $(s, d, w)$ with $d \in [1, D_s]$ coprime to $Q_z$ and $w \in (X_s/(2d), X_s/d]$ coprime to $Q_y$ yields a distinct element $x = s d w \in B(\mathrm{Ps}) \setminus B(\mathrm{Ps} \mathbin{+\!\!+} [y])$. (The upper bound $X_s$ cancels automatically!)
   - Applying `card_coprime_Ioc_ge`, `sum_inv_coprime_ge`, and `prod_one_sub_inv_prime_ge` captures at least $\frac{c_0}{4}$ of each slice minus a constant $O_{z,y}(1)$. Summing over $s \le S_0$ yields
     $$|B(\mathrm{Ps} \mathbin{+\!\!+} [y])| \le \left(1 - \frac{c_0}{4}\right) |B(\mathrm{Ps})| + \frac{c_0}{4} \eta n + C.$$
7. **Multi-scale induction** (`exists_multiscale_cover`): Choose $P_1$ first so that $\prod_{p \le P_1} (1 - 1/p) < \frac{\delta}{8 K_{\min}}$; this bounds **all** dropped small fibers ($u_j K_{\min} > n$) simultaneously because $P_1 \le P_j \implies u_j \le u_1$. Choose $M$ so $(1 - c_0/4)^M < \delta / 4$, append $M$ primes via `single_scale_step` with $\eta = \delta / 4$, and pick $N_0$ large enough that $W_{\max} \le N_0$ (eliminating $u_j = 1$) and additive constants are $\le (\delta/4) n$. The uncovered set in $[1, n]$ has size $\le \delta n$ for all $n \ge N_0$.

### 3.4. $T$-Depth Nested Hierarchy and Weight Decay (`Erdos872/MainProof.lean`)

Given $\varepsilon > 0$:
1. Pick $T \ge 1$ such that $(2/3)^{T - 1} \le \varepsilon / 8$, and set $\delta = \varepsilon / (8 T)$.
2. Build depth parameters `specs = [s_0, ..., s_{T-1}]` **bottom-up** (`build_specs`) so that for each depth $d$:
   - $K_d \ge \max(3, \lceil 8 T / \varepsilon \rceil + 1)$,
   - $K_d \ge N_0(s_{d+1})$ for $d + 1 < T$,
   - $K_d \ge \lceil 8 T^2 W_j / \varepsilon \rceil + 1$ for all $j > d$.
3. For any $n \ge N_{\mathrm{final}} := \max(1, N_0(s_0), \lceil 8 (\sum_d W_d) / \varepsilon \rceil + 1)$, construct fiber lists $F_0, \dots, F_{T-1}$ **top-down** (`mkHierarchy`) using `multiScaleFibers` at depth $0$ and `refineFibers` (applying `scaleFiber` inside each parent fiber and sorting by decreasing weight) at depths $1, \dots, T - 1$.
4. Play `priorityStrategy (F_0.map root ++ ... ++ F_{T-1}.map root)`. No root $f.\mathrm{root}$ at depth $d$ divides any earlier root $p.\mathrm{root}$ at depth $d_1 < d$ (since $f$ has an ancestor `anc` at depth $d_1$ with $\mathrm{anc.root} \mid f.\mathrm{root} < p.\mathrm{root}$, forcing `anc = p` by disjointness, contradiction).
5. At each depth $d + 1$, every active child fiber $g \in \mathrm{surv}_{d+1} \cup \mathrm{played}_{d+1}$ must have its parent $f \in \mathrm{surv}_d$ (if $a \in A$ divides $f.\mathrm{root}$, then $a \mid f.\mathrm{root} \mid g.\mathrm{root}$ with $a < g.\mathrm{root}$, killing $g$ and forbidding $g.\mathrm{root} \in A$). Since $K_{d+1} \ge 3$, every $g$ satisfies $3 w(g) \le 2 |g.\mathrm{elems}|$ and every $f$ satisfies $|f.\mathrm{elems}| \le 2 w(f)$, so (`parent_child_weight_ineq`):
   $$3 (V_{d+1} + Q_{d+1}) \le 4 V_d.$$
   Combining with `phase_majorization` ($V_{d+1} \le E_{d+1} + Q_{d+1}$) gives
   $$6 V_{d+1} \le 4 V_d + 3 E_{d+1} \implies V_{d+1} \le \tfrac{2}{3} V_d + E_{d+1}.$$
   By induction from $V_0 \le n$,
   $$V_{T-1} \le \left(\frac{2}{3}\right)^{T - 1} n + \sum_{m = 0}^{T - 1} E_m \le \left(\frac{1}{8} + \frac{1}{8} + \frac{1}{8}\right) \varepsilon n = \frac{3}{8} \varepsilon n.$$
6. Decompose any terminal primitive set $A$ into 4 buckets:
   - Elements of $[1, n]$ uncovered by $F_0$: $\le \delta n$.
   - Elements in gaps between $F_d$ and $F_{d+1}$ ($0 \le d < T - 1$): $\le (T - 1) \delta n$. (Together with bucket 1: $\le T \delta n = \frac{1}{8} \varepsilon n$.)
   - Elements inside killed fibers across all depths $0 \le d < T$: at most $1$ per fiber, total $\le \sum_{d=0}^{T-1} n / K_d \le \frac{1}{8} \varepsilon n$.
   - Elements inside surviving depth-$(T-1)$ fibers: at most $w(f)$ per fiber, total $\le V_{T-1} \le \frac{3}{8} \varepsilon n$.

   Therefore $|A| \le \frac{5}{8} \varepsilon n < \varepsilon n$, and `L_le_of_strategy` yields $L(n) < \varepsilon n$.

---

## 4. Correspondence Between Proof and Lean 4 Code

| Mathematical Result | Lean Identifier | File |
| --- | --- | --- |
| Game definitions (`IsPrimitive`, `GamePos`, `L`) | `Erdos872.L` | `Erdos872/Statement.lean` |
| Strategy upper bound bridge | `Erdos872.L_le_of_strategy` | `Erdos872/GameEngine.lean` |
| Priority strategy & phase majorization | `Erdos872.phase_majorization` | `Erdos872/GameEngine.lean` |
| Dyadic chain bound on odd rough fibers | `Erdos872.card_primitive_inter_roughFiber_le` | `Erdos872/RoughFibers.lean` |
| Disjoint multi-scale rough fibers | `Erdos872.multiScaleFibers`, `Erdos872.roughFiber_unique_owner` | `Erdos872/RoughFibers.lean` |
| Child fiber scaling | `Erdos872.scaleFiber` | `Erdos872/RoughFibers.lean` |
| Chebyshev–Mertens upper bound | `Erdos872.sum_log_div_prime_le` | `Erdos872/DensityLemma.lean` |
| Unconditional Mertens lower bound | `Erdos872.prod_one_sub_inv_prime_ge` | `Erdos872/DensityLemma.lean` |
| Divergence of prime reciprocals | `Erdos872.exists_prime_prod_lt` | `Erdos872/DensityLemma.lean` |
| Periodic coprime counting & harmonic sum | `Erdos872.card_coprime_Ioc_ge`, `Erdos872.sum_inv_coprime_ge` | `Erdos872/DensityLemma.lean` |
| Smooth-part Markov tail | `Erdos872.exists_smoothPart_tail_bound` | `Erdos872/DensityLemma.lean` |
| Single-scale capture step | `Erdos872.slice_cap_lower`, `Erdos872.single_scale_step` | `Erdos872/DensityLemma.lean` |
| Unconditional multi-scale density lemma | `Erdos872.exists_multiscale_cover` | `Erdos872/DensityLemma.lean` |
| Bottom-up spec & top-down hierarchy | `Erdos872.build_specs`, `Erdos872.mkHierarchy` | `Erdos872/MainProof.lean` |
| Parent-child weight decay | `Erdos872.parent_child_weight_ineq` | `Erdos872/MainProof.lean` |
| $L(n) = o(n)$ | `Erdos872.erdos_872_o_n` | `Erdos872/MainProof.lean` |
| Disproof of Part (i) | `Erdos872.erdos_872_parts_i_disproof` | `Erdos872/MainProof.lean` |
| Proof of Part (ii) | `Erdos872.erdos_872_parts_ii` | `Erdos872/MainProof.lean` |
| Sanity check $L(2) = 1$ | `Erdos872.L_two` | `Erdos872/MainProof.lean` |

---

## 5. Scope and Limitations

- **Non-effective bounds:** The threshold $N_0(\varepsilon)$ produced by `exists_multiscale_cover` and `build_specs` is tower-type (iterated primorials and squares at each scale and depth). The proof establishes $L(n) = o(n)$ with no claim of an optimal quantitative rate.
- **Prior announcement & concurrent formalizations:** Om Buddhdev (`sensho.xyz`) announced $L(n) = o(n)$ in July 2026 and later published a Palomar-registered unconditional Lean 4 formalization with stronger quantitative polylogarithmic bounds (`google-deepmind/formal-conjectures` PR #10817, `PALOMAR-2026-12-19-000072`, December 19, 2026). Mira Leung also posted an unconditional inline Lean 4 formalization (`google-deepmind/formal-conjectures` PR #8872, December 2026). Our work is an independent, qualitative elementary proof and formalization.
- **Review status:** Machine-checked by the Lean 4 kernel (`leanprover/lean4:v4.34.1`) with only standard axioms `[propext, Classical.choice, Quot.sound]`; independent human mathematical review of the exposition is welcome.
