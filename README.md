# Conjecture 11: Collision-free endings of squares and cubes

**Claim:** Conjecture 11 is true. The proof below is a human-readable account of the argument formalized in Lean 4 as `Nice11.conjecture11 : Nice11.Conjecture11`. It proves the stated asymptotic without assuming that the digits are independent or using numerical extrapolation.

## 1. Statement and strategy

Let p tend to infinity through primes congruent to 13 modulo 20, and put k = floor(p/5). Choose a residue r uniformly modulo p^k, subject to r = 2 modulo p. Write P_p for the probability that the lowest k base-p digits of r² and r³, including zero padding, are collectively distinct. Define

$$R_p=\frac{(p-2)_{2k-2}}{p^{2k-2}},$$

where the numerator is a falling factorial. We prove

$$\log P_p-\log R_p=o(p).$$

Equivalently, for every ε > 0, eventually both probabilities are positive and

$$R_p e^{-\varepsilon p}\le P_p\le R_p e^{\varepsilon p}.$$

The argument actually gives the upper inequality for every depth 1 ≤ k ≤ p/4, and the lower inequality for 1 ≤ k ≤ p/5, uniformly in the depth, for sufficiently large primes, without the congruence restriction. We only need the common range here.

The central difficulty is that the next square and cube digits are not independent. In fact, given the root prefix, they lie on an affine line. We exploit that structure in two different ways. For the upper bound we use a bounded-complexity Fourier partition and a weighted counting argument that includes rare, highly structured paths. For the lower bound we choose only successful extensions and prove that their unused-digit sets remain Fourier-uniform on average.

Throughout, p is a sufficiently large prime, all field arithmetic is in F_p, and E_x denotes the normalized average over F_p.

## 2. Arithmetic of digit extensions

A depth-j prefix r_j is the least nonnegative representative of r modulo p^j. Call it valid if the first j digits of each power are collectively distinct. A valid prefix has a set S_j of 2j used labels and an unused-label indicator u_j = 1_{F_p \\ S_j}. Its density is q_j = 1 − 2j/p. At depth one the labels are 4 and 8, so validity is automatic for p > 8.

Append a root digit t by setting r_{j+1} = r_j + t p^j. Expanding the square and cube modulo p^{j+1} gives their next digits y and z:

$$y=\left\lfloor r_j^2/p^j\right\rfloor+4t,\qquad z=\left\lfloor r_j^3/p^j\right\rfloor+12t \pmod p.$$

Consequently y is uniform when t is uniform, and

$$z=3y+c_j,\qquad c_j=\left\lfloor r_j^3/p^j\right\rfloor-3\left\lfloor r_j^2/p^j\right\rfloor\pmod p.$$

The child succeeds precisely when u_j(y)u_j(z)=1 and y≠z. Let C_j denote the number of successful children and s_j=C_j/p. The independent-digit benchmark for this extension is

$$b_j=(1-2j/p)(1-(2j+1)/p),\qquad R_p=\prod_{j=1}^{k-1}b_j.$$

Since y and z each run bijectively through the field, at most 4j choices are forbidden by previously used labels and at most one more by y=z. Thus C_j ≥ p−4j−1. For j≤p/5 and p≥10 this gives s_j≥1/10. In particular, there is always a successful extension at the depths needed in the lower bound.

### Bounded multiplicity of the next offset

The essential arithmetic estimate is that for any fixed valid prefix r_j, j≥2, each possible next offset c_{j+1} is realized by at most four values of t.

Write H(X)=X³−3X² and let x_1 be the second root digit. Necessarily x_1≠0: otherwise the second digits of the square and cube would both be zero. With r'=r_j+t p^j,

$$H(r')-H(r_j)=3r_j(r_j-2)t p^j+3(r_j-1)t^2p^{2j}+t^3p^{3j}.$$

The difference is divisible by p^{j+1}; after division by p^{j+1} and reduction modulo p it is 6x_1t. Therefore floor(H(r')/p^{j+1}) is an affine bijective function of t modulo p. The offset c_{j+1} differs from this floor by one of 0,1,2,3: this follows by separating the fractional parts of r'³/p^{j+1} and r'²/p^{j+1}. For each of the four corrections there is at most one t giving a specified offset.

Under uniform extension the conditional mass of any offset is thus at most 4/p. Under uniform successful extension, provided C_j≥γp, it is at most 4/(γp). Neither assertion requires offsets at different depths to be independent.

## 3. Fourier preliminaries

Use the characters χ_a(x)=exp(2πiax/p), with normalized Fourier coefficients f̂(a)=E_x f(x) overline(χ_a(x)). Changing the sign convention has no effect on the estimates. Parseval reads

$$\sum_a|\widehat f(a)|^2=\mathbb E_x|f(x)|^2.$$

For the affine correlation

$$K(f,g;c)=\mathbb E_x f(x)g(3x+c),$$

expansion in characters and orthogonality give

$$\mathbb E_c|K(f,g;c)|^2=\sum_b|\widehat f(-3b)|^2|\widehat g(b)|^2.\tag{1}$$

In particular, if g has mean zero and all its nonzero coefficients are bounded by e, the right-hand side is at most e² E_x|f(x)|². For a 0–1 mask u of mean q whose nonzero coefficients are bounded by e, applying (1) to u−q gives

$$\mathbb E_c|K(u,u;c)-q^2|^2\le e^2.$$

For a≠0, applying (1) to f=uχ_a and g=u gives

$$\mathbb E_c|K(u\chi_a,u;c)|^2\le 2e^2.$$

Indeed the b=0 term is at most e², and the remaining terms are bounded by e² E|uχ_a|². The corresponding first absolute moments are at most 3e (a convenient generous bound). If the offset is selected by a successful extension with C_j≥γp, bounded multiplicity increases this bound by at most 4/γ, giving 12e/γ. These facts are the Fourier estimates used below.

## 4. Upper bound: a partition adapted to a whole path

A direct assertion that all valid paths have Fourier-uniform unused masks would be false or at least unjustified. Instead we regularize each path separately, using only polynomially many candidate partitions.

Fix δ>0 and a Fourier tolerance e>0, independent of p. For a partition π of the field, let v_j=E(u_j | π) be the average of the mask on each cell, and define

$$h_j=\frac{u_j-v_j}{v_j+\delta}.$$

The residual has zero mean on every cell and |h_j|≤1/δ. We claim there are constants d,K, depending only on δ,e, and a family of at most (p+1)^d partitions, each with at most K cells, such that every valid path of length k≤p admits a partition in the family for which every coefficient of every h_j has absolute value at most e.

Here is the energy-increment proof. For two masks u,u', cell averaging contracts normalized L¹, and subtracting the two fractions yields

$$\|h-h'\|_1\le (2/\delta+1/\delta^2)\|u-u'\|_1.$$

Since used sets increase by two labels per step, ||u_j−u_l||₁=2|j−l|/p. It suffices to obtain tolerance e/2 on a grid of a bounded number J of depths, spaced by a sufficiently small fixed multiple of p; then stability gives tolerance e at every depth (for sufficiently large p).

Choose a fixed finite quantization of the complex unit circle fine enough to approximate every character pointwise within eδ/4 (or any smaller positive tolerance). If a residual at a sampled depth has a Fourier coefficient larger than e/2, refine the current partition by the quantized values of that character. The denominator v_j+δ is measurable on the old partition, and the quantized character is measurable on the refined partition. Its pairing with the residual still has magnitude greater than e/4. If v'_j is the new cell average, the defining property of conditional averaging allows u_j−v_j in that pairing to be replaced by v'_j−v_j. Cauchy–Schwarz, using a test function of norm bounded by a fixed multiple of 1/δ, shows ||v'_j−v_j||₂ is bounded below by a positive constant depending only on δ,e. The squared projection energy E|v_j|² increases by exactly ||v'_j−v_j||₂². At other sampled depths the energies cannot decrease. Their sum is at most J, so only a bounded number d of refinements are possible.

Each refinement uses one of p characters and a fixed number of quantization values. The resulting partitions are specified by subsets of at most d frequencies; there are at most (p+1)^d choices and a bounded number K of cells. This proves the claim without a probabilistic assumption about the masks.

## 5. Upper bound: weighted counting and depletion

Fix one candidate partition. At a valid row assign a successful child with labels y,z the raw weight

$$\frac{1}{p(v_j(y)+\delta)(v_j(z)+\delta)}.$$

Assign zero weight to unsuccessful children and let Z_j be the row sum. Divide the raw weights by Z_j when positive, taking the row to be zero otherwise. The normalized weights have row sum at most one, so the sum of their products over terminal paths is at most one. The original uniform-path probability for a valid path is exactly its normalized weighted-path mass times

$$\prod_{j=1}^{k-1}(v_j(y_j)+\delta)(v_j(z_j)+\delta)Z_j.\tag{2}$$

This is simply a finite counting identity, not a claim of independence.

### Controlling the normalizers

Since u_j/(v_j+δ)≤1+h_j, and the factors on both sides are nonnegative, ignoring the exclusion y=z only increases the row sum. The zero mean of h_j and the affine bijection give

$$0\le Z_j\le 1+|K(h_j,h_j;c_j)|,\qquad Z_j\le\delta^{-2}.$$

The offset c_j is determined by the prefix, so it is essential to use the older mask h_{j-1} when applying the multiplicity estimate. For a regular older mask, (1) gives E_c|K(h_{j-1},h_{j-1};c)|²≤e²/δ². For a threshold η>0, the fraction of offsets with absolute correlation greater than η is at most e²/(δ²η²). Bounded multiplicity therefore bounds the conditional probability of such a marked extension by

$$\nu=4e^2/(\delta^2\eta^2)$$

under the original uniform-root law. Define marks to occur only when the older prefix is valid and regular and has depth at least two; otherwise the mark is absent. This makes the conditional bound valid on the entire uniform tree. For an unmarked step on a regular valid path, changing the older mask to the current mask costs at most 4(2/δ+1/δ²)/(δp), by the L¹ stability above and |h|≤1/δ. Thus Z_j≤1+η+O_δ(1/p), except at marked steps or the first two rows. Always Z_j≤δ⁻².

For any integer h, the probability of at least h marks along a path of n=k−1 extensions is at most 2^n ν^h (when ν≤1): for each prescribed set of h times, iterated conditional expectation bounds the probability by ν^h, and there are at most 2^n subsets. This is under the original uniform law, not a law conditioned on eventual validity.

### Controlling the depletion factors

A cell of size m with n currently unused labels has v=n/m. If s∈{0,1,2} labels are consumed from this cell at a step, its contribution to the logarithm of the first two factors in (2) is s log(n/m+δ). Both digits use the *old* cell density, even when they lie in the same cell.

Because log is increasing,

$$s\log(n/m+\delta)\le m\int_{(n-s)/m}^{n/m}\log(x+\delta)\,dx+2\left[\log(n/m+\delta)-\log((n-s)/m+\delta)\right].$$

The correction telescopes over each cell, and so is bounded above by 2 log((1+δ)/δ). Define

$$F_\delta(q)=\int_q^1\log(x+\delta)\,dx.$$

Including the first two removals at depth zero only adds nonnegative log terms (their old density is one). Summing the integral bound over all cells and using concavity of F_δ yields

$$\sum_{j=1}^{k-1}\log[(v_j(y_j)+\delta)(v_j(z_j)+\delta)]\le pF_\delta(1-2k/p)+2K\log((1+\delta)/\delta).\tag{3}$$

Concavity follows from F''_δ(q)=−1/(q+δ), and the size-weighted mean final unused density is 1−2k/p. The cell count is bounded independently of p. This handles cells becoming empty and two removals in one cell without approximation.

### Completing the upper estimate

For k≤p/4 we have q=1−2k/p≥1/2. Then F_δ(q)≤F_0(q)+2δ. Moreover

$$pF_0(q)\le\log R_p,$$

by comparing the decreasing-in-time log factors with their integral (the first two factors, for labels 0 and 1 already excluded from the random model, only increase the benchmark when omitted). More explicitly, log R_p=Σ_{i=2}^{2k−1} log(1−i/p), a left-endpoint Riemann sum with the nonpositive i=0,1 terms omitted. Also R_p≥e^{-p} in this depth range, since there are at most p/2 factors, each at least 1/2.

For fixed desired error τ>0 choose δ≤min(1,τ/16), η=τ/16, ℓ=τ/8, a=δ⁻², and b=τ/(8a). For sufficiently large p the unmarked normalizer bound is at most exp(ℓ), and all normalizers are at most exp(a). Choose the Fourier tolerance e so small that the conditional mark probability is at most ν_0=exp(−3/b); this is possible independently of p. Set h=ceil(bp). The exceptional-path mass is at most 2^{k−1}ν_0^h≤exp(−2p). On a regular path with at most h marks, (2)–(3) bound its uniform mass by its normalized weighted mass times

$$R_p\exp((2\delta+\ell+ab)p+O_{\delta,e,\tau}(1))\le R_p\exp(\tau p/2+O_{\delta,e,\tau}(1)).$$

The first two rows and rounding h contribute only constants. Summing normalized masses costs at most one for each partition. Summing both the regular and exceptional bounds over the at most (p+1)^d candidate partitions covers all valid paths. Since d is fixed, polynomial factors and constant multipliers are absorbed into exp(τp/2) for sufficiently large p. This proves P_p≤R_p exp(τp).

## 6. Lower bound: greedy extensions and Fourier drift

We now use a different law G: begin at the valid prefix 2 and choose uniformly among its successful children at each step. Up to depth k≤p/5 every valid row has success fraction at least γ=1/10, so G has total mass one. Write H_j for the history through depth j. If W=Π_{j=1}^{k−1}s_j is the product of actual success fractions along the greedy path, the exact change-of-measure identity is

$$P_p=\mathbb E_G W.\tag{4}$$

Indeed each greedy path has mass Π C_j⁻¹, and multiplication by W gives its original uniform probability p^{−(k−1)}.

For each nonzero frequency a let X_j(a)=p û_j(a), and let M_j be the maximum of the absolute values of its real and imaginary parts over all nonzero frequencies. Then every nonzero normalized coefficient is bounded by 2M_j/p. Initially M_1≤2, since the mask is the full alphabet minus two points. The exact increment is

$$X_j(a)-X_{j+1}(a)=Y_j(a)=\overline{\chi_a(y_j)}+\overline{\chi_a(z_j)},\qquad |Y_j(a)|\le2.$$

For clarity we can use χ instead of its conjugate by replacing a with −a. In a row with offset c, the average of χ_a(y)+χ_a(z) over the successful children is bounded in norm by

$$\frac{|K(u\chi_a,u;c)|+|K(u\chi_{3a},u;c)|+2/p}{\gamma}.\tag{5}$$

To see this, replace the successful sum by the sum weighted by u(y)u(3y+c). The single forbidden fixed point changes each character sum divided by p by at most 1/p. The identity χ_a(3y+c)=χ_a(c)χ_{3a}(y) and division by the success fraction give (5).

If H_j is known, the offset for the next row has mass at most 4/(γp) per value. Also the unused mask changes at two points, so the normalized L¹ difference is 2/p. Replacing the child mask with the older mask in each modulated correlation costs at most 4/p, by the triangle inequality and the affine bijection. Section 3 therefore bounds the conditional mean of the next increment, averaged over the two successive greedy choices:

$$|\mathbb E_G[Y_{j+1}(a)\mid H_j]|\le (24e/\gamma+10/p)/\gamma,$$

where e bounds the old nonzero normalized Fourier coefficients. This holds for j≥2 at the required depths. Inserting e=(2M_j+1)/p and γ=1/10 gives

$$|\mathbb E_G[Y_{j+1}(a)\mid H_j]|\le (5000/p)(M_j+1).\tag{6}$$

The constant is deliberately generous. This delayed conditional bound is the important point: bounding the drift directly at the current offset would not justify (6).

## 7. Lower bound: fourth moments and accumulated drift

Here is the finite martingale argument used in the Lean formalization. Fix a frequency and either its real or imaginary coordinate, and call the corresponding real increment f_j (so |f_j|≤2). Let μ_j=E_G(f_j|H_j) and d_j=E_G(μ_{j+1}|H_j). Both are bounded by 2. Where a row has no successful child, its mean can be defined as zero; this convention causes no difficulty in the following finite weighted-tree estimates. Define

$$A_j=f_j-\mu_j,\qquad B_j=\mu_{j+1}-d_j.$$

Both are ordinary martingale differences for the step from H_j to H_{j+1}, and both are bounded in absolute value by 4. The exact telescoping identity is

$$\sum_{j=1}^{n} f_j=\sum_{j=1}^{n}A_j+\sum_{j=1}^{n}B_j+\sum_{j=1}^{n}d_j+\mu_1-\mu_{n+1}.$$

The same identity and moment inequalities hold for subprobability rows of mass zero or one; in the range used here all visited rows have mass one. Thus no special even/odd martingale construction is needed.

For bounded centered real increments of magnitude at most L, the second moment of the partial sum at step n is at most nL² and the fourth moment is at most 4n²L⁴. For the latter, expand (S+D)^4, cancel the conditional S³D term, and use 4|S||D|³≤2S²D²+2D⁴. The resulting increment in the fourth moment is at most 8 E(S²)L²+3L⁴; summing and using the second-moment estimate proves the stated bound. The identical estimates for zero-or-one row masses follow by replacing any nonnegative retained term by its full mass upper bound.

Apply this to each of the two centered sums for each of at most 2p real/imaginary frequency coordinates. For T>0, |x|≤T+x⁴/T³. Consequently the sum of the two maxima of the centered sums has a common nonnegative envelope E_n with expectation bounded by

$$\mathbb E_G E_n\le2T+4096pn^2/T^3\le2T+4096p^3/T^3.\tag{7}$$

This uses only fixed-depth moment estimates, not an unproved bound on a maximum over all times. Combining (6), (7), the initial bound 2, the telescoping boundary bound 4, and the first uncontrolled delayed drift bound 2 gives pathwise

$$M_{n+1}\le E_n+8+\sum_{j=1}^n(5000/p)(M_j+1).$$

(The sum includes a nonnegative allowance at the first row.) Put m_j=E_G(M_j+1) and B=2T+4096p³/T³+9. The consistency of the greedy prefix law now gives m_{n+1}≤B+(5000/p)Σ_{j=1}^n m_j. By induction, m_{n+1}≤B(1+5000/p)^n≤B exp(5000n/p). Since n≤p/5, this is at most B exp(1000). Taking T=p^{3/4} proves

$$\sup_{j\le k}\mathbb E_G(M_j+1)=O(p^{3/4})=o(p).\tag{8}$$

The constants are far too large to be useful for finite search bases, but suffice for the asymptotic statement.

## 8. Lower bound: survival deficits and Jensen

Set D_j=max(0,b_j−s_j). Only a deficit below the benchmark can hurt the lower bound. For a row with unused mask u and offset c, |s_j−K(u,u;c)|≤1/p, from the exclusion of the one affine fixed point.

For the row after a successful child of H_j, the benchmark b_{j+1} is at most the square of the *old* unused density q_j. Replacing the child mask by the old mask in its overlap correlation costs at most 4/p. Hence

$$D_{j+1}\le |K(u_j,u_j;c_{j+1})-q_j^2|+5/p.$$

For j≥2 use the conditional offset bound and Section 3, with e=(2M_j+1)/p. With γ=1/10, the resulting estimate is

$$\mathbb E_G[D_{j+1}\mid H_j]\le (250/p)(M_j+1).$$

Thus (8) gives a uniform o(1) bound on expected deficits after the first two rows. Those first two are bounded by 1 each. For D=Σ_{j=1}^{k−1}D_j, it follows that E_G D=o(p).

Both b_j and s_j are positive, b_j≤1, and s_j≥1/10. If s_j≥b_j, then log(s_j/b_j)≥0. Otherwise log b_j−log s_j≤10(b_j−s_j) by integrating 1/x between s_j and b_j. Consequently

$$W\ge R_p e^{-10D}.$$

Apply (4) and the convexity of the exponential to obtain

$$P_p\ge R_p\mathbb E_G e^{-10D}\ge R_p e^{-10\mathbb E_G D}=R_p\exp(-o(p)).$$

This proves the lower bound and positivity.

## 9. Conclusion

Combining the upper and lower inequalities, for each ε>0 and all sufficiently large primes in the stated congruence class,

$$e^{-\varepsilon p}\le P_p/R_p\le e^{\varepsilon p}.$$

Therefore

$$\boxed{P_p=\frac{(p-2)_{2k-2}}{p^{2k-2}}\exp(o(p)),\qquad k=\lfloor p/5\rfloor.}$$

This resolves Conjecture 11. As a consequence, a Riemann-sum evaluation gives log(P_p)/p → −2/5−(3/5)log(3/5) ≈ −0.0935046. The result concerns the leading exponential order; it does not claim P_p/R_p→1 or give a useful finite-p error estimate.

## 10. Formal verification and correspondence

The Lean project uses Lean 4.37.0-rc1 with Mathlib v4.37.0-rc1. The final unconditional theorem `Nice11.conjecture11` proves the fixed target in `Nice11/Target.lean`. The supplied verification output records successful builds of all modules and the complete project, successful `VerifyFinal.lean` and `AuditAll.lean` runs, and the axiom dependencies of the final theorem as `[propext, Classical.choice, Quot.sound]`. No `sorryAx` or nonstandard axiom occurs in that dependency list. The final source has not been independently rebuilt for this write-up.

The main correspondences are:

| Argument | Lean declarations |
|---|---|
| Affine digit arithmetic and bounded offset multiplicity | `affine_digit_pair`, `offset_fiber_bound`, `successfulDigits_lower` |
| Uniform finite partition family | `uniform_path_regular_family` |
| Conditional exceptional-offset bounds | `exceptionalRows_mass`, `exceptionalRows_tail`, `treeNormalizer_unmarked_child` |
| Weighted path counting and depletion | `normalizedWeightedEdge_factor`, `valid_path_pair_depletion_after_first`, `regular_survival_path_bound` |
| Upper asymptotic | `upper_probability_eventual`, `conjecture11_upper` |
| Fourier correlations and delayed drift | `successfulOffset_modulated_mean`, `greedyPairTwoStep_drift`, `greedyDelayedPart_drift` |
| Centered fourth moments and common envelope | `centered_tree_fourth`, `delayedPath_fourth_bounds`, `greedyNoiseEnvelope_mean` |
| Fixed-depth Fourier regularity | `greedyDriftBudget_gronwall`, `greedyFourierMax_mean_eventual` |
| Deficit and lower asymptotic | `survivalDeficit_child_mean`, `probability_lower_by_deficit`, `conjecture11_lower` |
| Final assembly | `Nice11.conjecture11` |

The website's separately developed Lean target `Niceness.conj11` uses the same division/remainder digit formula, a list `Nodup` condition instead of injectivity over digit positions, rational rather than real counts divided by sample size, a natural descending factorial rather than the explicit real product, and ratio inequalities instead of a multiplicative sandwich. These definitions represent the same mathematics on the required prime/depth range. A formal compatibility lemma against the website's unmodified source files has not yet been compiled; the verified theorem is the `Nice11` target, not a claimed compilation of `Niceness.conj11` itself.

Problem source: https://niceness.sidequests.space/11/ . Website Lean statements: https://github.com/danstoyell/nice_numbers_research/blob/main/conjectures/lean/NicenessConjectures/Statements.lean .
