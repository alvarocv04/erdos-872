import Erdos872.GameEngine

/-!
# Erdős Problem 872 — Multi-Scale Rough Fibers & Dyadic Weight Bound

Defines:
1. `smoothPart P x` and `roughPart P x` with full multiplicative/divisibility API.
2. `oddPart x` and the dyadic chain bound: for any primitive set `A` and odd root `u`,
   `(A ∩ {u * d : 1 ≤ d ≤ n / u}).card ≤ (n / u + 1) / 2`.
3. `nextPrime P`, `keptRootSet n Ps K_min`, `mkRoughFiber`, and proof of pairwise
   disjointness across all scales, upward closure in `Icc 2 n`, and cardinality/weight bounds.
4. `scaleFiber` for nesting a child fiber of `{2, ..., n / u}` inside parent fiber `F(u)`.
-/

namespace Erdos872

noncomputable section

/-! ## Smooth and Rough Parts -/

/-- Product of prime-power factors of `x` with prime `p ≤ P`. -/
def smoothPart (P x : ℕ) : ℕ :=
  ∏ p ∈ x.primeFactors.filter (· ≤ P), p ^ x.factorization p

/-- Product of prime-power factors of `x` with prime `p > P`. -/
def roughPart (P x : ℕ) : ℕ :=
  ∏ p ∈ x.primeFactors.filter (P < ·), p ^ x.factorization p

lemma smoothPart_pos (P x : ℕ) : 0 < smoothPart P x := by
  unfold smoothPart
  refine Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _

lemma roughPart_pos (P x : ℕ) : 0 < roughPart P x := by
  unfold roughPart
  refine Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _

lemma smoothPart_mul_roughPart (P x : ℕ) (hx : x ≠ 0) :
    smoothPart P x * roughPart P x = x := by
  unfold smoothPart roughPart
  have hpart : (x.primeFactors.filter (· ≤ P)) ∪ (x.primeFactors.filter (P < ·)) = x.primeFactors := by
    ext p; simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; by_cases hp : p ≤ P <;> [exact Or.inl ⟨h, hp⟩; exact Or.inr ⟨h, by omega⟩]
  have hdisj : Disjoint (x.primeFactors.filter (· ≤ P)) (x.primeFactors.filter (P < ·)) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    have := (Finset.mem_filter.mp h1).2
    have := (Finset.mem_filter.mp h2).2
    omega
  rw [← Finset.prod_union hdisj, hpart]
  exact Nat.prod_factorization_pow_eq_self hx

lemma smoothPart_dvd (P x : ℕ) (hx : x ≠ 0) : smoothPart P x ∣ x :=
  ⟨roughPart P x, (smoothPart_mul_roughPart P x hx).symm⟩

lemma roughPart_dvd (P x : ℕ) (hx : x ≠ 0) : roughPart P x ∣ x :=
  ⟨smoothPart P x, by rw [mul_comm, smoothPart_mul_roughPart P x hx]⟩

lemma smoothPart_le (P x : ℕ) (hx : x ≠ 0) : smoothPart P x ≤ x :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hx) (smoothPart_dvd P x hx)

lemma roughPart_le (P x : ℕ) (hx : x ≠ 0) : roughPart P x ≤ x :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hx) (roughPart_dvd P x hx)

lemma factorization_smoothPart (P x p : ℕ) :
    (smoothPart P x).factorization p = if p ≤ P then x.factorization p else 0 := by
  unfold smoothPart
  rw [Nat.factorization_prod (fun q hq => (pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos _).ne')]
  simp only [Finset.sum_apply']
  by_cases hp : p ∈ x.primeFactors.filter (· ≤ P)
  · have hle : p ≤ P := (Finset.mem_filter.mp hp).2
    rw [ite_eq_left hle, Finset.sum_eq_single p]
    · have hpr : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      simp [hpr.factorization_pow]
    · intro q hq hqp
      have hqr : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
      simp [hqr.factorization_pow, Finsupp.single_eq_of_ne hqp.symm]
    · intro h; exact absurd hp h
  · rw [Finset.sum_eq_zero]
    · split_ifs with hle
      · symm
        rw [Nat.factorization_eq_zero_iff]
        by_contra h
        push Not at h
        have hmem : p ∈ x.primeFactors := by
          rcases h with ⟨hp_prime, hpdvd, hx0⟩
          exact Nat.mem_primeFactors.mpr ⟨hp_prime, hpdvd, hx0⟩
        exact hp (Finset.mem_filter.mpr ⟨hmem, hle⟩)
      · rfl
    · intro q hq
      have hqp : q ≠ p := fun h => hp (h ▸ hq)
      have hqr : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
      simp [hqr.factorization_pow, Finsupp.single_eq_of_ne hqp.symm]

lemma factorization_roughPart (P x p : ℕ) :
    (roughPart P x).factorization p = if P < p then x.factorization p else 0 := by
  unfold roughPart
  rw [Nat.factorization_prod (fun q hq => (pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos _).ne')]
  simp only [Finset.sum_apply']
  by_cases hp : p ∈ x.primeFactors.filter (P < ·)
  · have hlt : P < p := (Finset.mem_filter.mp hp).2
    rw [ite_eq_left hlt, Finset.sum_eq_single p]
    · have hpr : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      simp [hpr.factorization_pow]
    · intro q hq hqp
      have hqr : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
      simp [hqr.factorization_pow, Finsupp.single_eq_of_ne hqp.symm]
    · intro h; exact absurd hp h
  · rw [Finset.sum_eq_zero]
    · split_ifs with hlt
      · symm
        rw [Nat.factorization_eq_zero_iff]
        by_contra h
        push Not at h
        rcases h with ⟨hp_prime, hpdvd, hx0⟩
        exact hp (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp_prime, hpdvd, hx0⟩, hlt⟩)
      · rfl
    · intro q hq
      have hqp : q ≠ p := fun h => hp (h ▸ hq)
      have hqr : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
      simp [hqr.factorization_pow, Finsupp.single_eq_of_ne hqp.symm]

lemma roughPart_mul_of_le (P x y : ℕ) (hx : x ≠ 0) (hy : y ≠ 0) :
    roughPart P (x * y) = roughPart P x * roughPart P y := by
  apply Nat.eq_of_factorization_eq (roughPart_pos P (x * y)).ne'
    (mul_pos (roughPart_pos P x) (roughPart_pos P y)).ne'
  intro p
  rw [factorization_roughPart, Nat.factorization_mul hx hy,
      Nat.factorization_mul (roughPart_pos P x).ne' (roughPart_pos P y).ne',
      Finsupp.add_apply, Finsupp.add_apply, factorization_roughPart, factorization_roughPart]
  split_ifs <;> simp

lemma smoothPart_mul_of_le (P x y : ℕ) (hx : x ≠ 0) (hy : y ≠ 0) :
    smoothPart P (x * y) = smoothPart P x * smoothPart P y := by
  apply Nat.eq_of_factorization_eq (smoothPart_pos P (x * y)).ne'
    (mul_pos (smoothPart_pos P x) (smoothPart_pos P y)).ne'
  intro p
  rw [factorization_smoothPart, Nat.factorization_mul hx hy,
      Nat.factorization_mul (smoothPart_pos P x).ne' (smoothPart_pos P y).ne',
      Finsupp.add_apply, Finsupp.add_apply, factorization_smoothPart, factorization_smoothPart]
  split_ifs <;> simp

lemma roughPart_eq_one_of_smooth (P d : ℕ) (hd : ∀ p ∈ d.primeFactors, p ≤ P) :
    roughPart P d = 1 := by
  unfold roughPart
  apply Finset.prod_eq_one
  intro p hp
  have h1 := (Finset.mem_filter.mp hp).1
  have h2 := (Finset.mem_filter.mp hp).2
  have := hd p h1
  omega

lemma roughPart_eq_self_of_rough (P u : ℕ) (hu : u ≠ 0) (hrough : ∀ p ∈ u.primeFactors, P < p) :
    roughPart P u = u := by
  have hsm : smoothPart P u = 1 := by
    unfold smoothPart
    apply Finset.prod_eq_one
    intro p hp
    have := hrough p (Finset.mem_filter.mp hp).1
    have := (Finset.mem_filter.mp hp).2
    omega
  have := smoothPart_mul_roughPart P u hu
  rw [hsm, one_mul] at this
  exact this

lemma roughPart_is_rough (P x : ℕ) : ∀ p ∈ (roughPart P x).primeFactors, P < p := by
  intro p hp
  have hfac : 0 < (roughPart P x).factorization p := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hp
    exact Nat.pos_of_ne_zero hp
  rw [factorization_roughPart] at hfac
  split_ifs at hfac with hlt
  · exact hlt
  · omega

lemma smoothPart_is_smooth (P x : ℕ) : ∀ p ∈ (smoothPart P x).primeFactors, p ≤ P := by
  intro p hp
  have hfac : 0 < (smoothPart P x).factorization p := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hp
    exact Nat.pos_of_ne_zero hp
  rw [factorization_smoothPart] at hfac
  split_ifs at hfac with hle
  · exact hle
  · omega

lemma roughPart_idem (P x : ℕ) : roughPart P (roughPart P x) = roughPart P x :=
  roughPart_eq_self_of_rough P (roughPart P x) (roughPart_pos P x).ne' (roughPart_is_rough P x)

lemma roughPart_of_roughPart_le {P P' : ℕ} (hPP' : P ≤ P') (x : ℕ) :
    roughPart P' (roughPart P x) = roughPart P' x := by
  apply Nat.eq_of_factorization_eq (roughPart_pos P' _).ne' (roughPart_pos P' _).ne'
  intro p
  rw [factorization_roughPart, factorization_roughPart, factorization_roughPart]
  split_ifs with h1 h2
  · rfl
  · omega
  · rfl

lemma roughPart_dvd_roughPart (P x y : ℕ) (hx : x ≠ 0) (hy : y ≠ 0) (hdvd : x ∣ y) :
    roughPart P x ∣ roughPart P y := by
  obtain ⟨k, rfl⟩ := hdvd
  have hk : k ≠ 0 := fun h => by simp [h] at hy
  rw [roughPart_mul_of_le P x k hx hk]
  exact dvd_mul_right _ _

lemma roughPart_mul_smooth_eq (P u d : ℕ) (hu : u ≠ 0) (hd : d ≠ 0)
    (hsmooth : ∀ p ∈ d.primeFactors, p ≤ P) :
    roughPart P (u * d) = roughPart P u := by
  rw [roughPart_mul_of_le P u d hu hd, roughPart_eq_one_of_smooth P d hsmooth, mul_one]

lemma roughPart_odd_of_two_le {P : ℕ} (hP : 2 ≤ P) (x : ℕ) : Odd (roughPart P x) := by
  rw [Nat.odd_iff]
  by_contra h
  have hdvd : 2 ∣ roughPart P x := by omega
  have hmem : 2 ∈ (roughPart P x).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hdvd, (roughPart_pos P x).ne'⟩
  have hlt := roughPart_is_rough P x 2 hmem
  omega

lemma roughPart_eq_of_eq_mul_of_lt_next {P Q u d : ℕ}
    (hu : u ≠ 0) (hd : d ≠ 0)
    (hQ : ∀ p : ℕ, p.Prime → P < p → Q ≤ p)
    (hdQ : d < Q) :
    roughPart P (u * d) = roughPart P u := by
  apply roughPart_mul_smooth_eq P u d hu hd
  intro p hp
  by_contra h
  push Not at h
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hQp : Q ≤ p := hQ p hp_prime h
  have hpd : p ≤ d := Nat.le_of_dvd (Nat.pos_of_ne_zero hd) (Nat.dvd_of_mem_primeFactors hp)
  omega

/-! ## Next Prime -/

/-- The smallest prime strictly greater than `P`. -/
def nextPrime (P : ℕ) : ℕ :=
  Nat.find (Nat.exists_infinite_primes (P + 1))

lemma nextPrime_prime (P : ℕ) : (nextPrime P).Prime :=
  (Nat.find_spec (Nat.exists_infinite_primes (P + 1))).2

lemma lt_nextPrime (P : ℕ) : P < nextPrime P := by
  have := (Nat.find_spec (Nat.exists_infinite_primes (P + 1))).1
  exact Nat.lt_of_succ_le this

lemma nextPrime_le_of_prime {P p : ℕ} (hp : p.Prime) (hPp : P < p) : nextPrime P ≤ p :=
  Nat.find_min' (Nat.exists_infinite_primes (P + 1)) ⟨by omega, hp⟩

/-! ## Odd Part & Dyadic Chain Bound -/

/-- Odd part of `x`: `x / 2 ^ v₂(x)`. -/
def oddPart (x : ℕ) : ℕ :=
  x / 2 ^ x.factorization 2

lemma oddPart_mul_two_pow (x : ℕ) : oddPart x * 2 ^ x.factorization 2 = x := by
  unfold oddPart
  exact Nat.div_mul_cancel (Nat.ordProj_dvd x 2)

lemma oddPart_eq_roughPart_two (x : ℕ) (hx : x ≠ 0) : oddPart x = roughPart 2 x := by
  apply Nat.eq_of_factorization_eq
  · intro h
    have := oddPart_mul_two_pow x
    rw [h, zero_mul] at this
    exact hx this.symm
  · exact (roughPart_pos 2 x).ne'
  · intro p
    have hmul := oddPart_mul_two_pow x
    have hop_ne : oddPart x ≠ 0 := by
      intro h; rw [h, zero_mul] at hmul; exact hx hmul.symm
    have h2_ne : 2 ^ x.factorization 2 ≠ 0 := pow_ne_zero _ (by decide)
    have hf := congrArg (fun m => m.factorization p) hmul
    rw [Nat.factorization_mul hop_ne h2_ne, Finsupp.add_apply,
        Nat.prime_two.factorization_pow] at hf
    rw [factorization_roughPart]
    by_cases hp2 : p = 2
    · subst hp2
      simp only [Nat.lt_irrefl, ↓reduceIte, Finsupp.single_eq_same] at hf ⊢
      have hop_not2 : ¬ 2 ∣ oddPart x := by
        intro h2
        have h2pow : 2 ^ (x.factorization 2 + 1) ∣ x :=
          calc 2 ^ (x.factorization 2 + 1)
              = 2 ^ x.factorization 2 * 2 := pow_succ 2 _
            _ ∣ 2 ^ x.factorization 2 * oddPart x := mul_dvd_mul_left _ h2
            _ = x := by rw [mul_comm, hmul]
        have hle := (Nat.prime_two.pow_dvd_iff_le_factorization hx).mp h2pow
        omega
      exact Nat.factorization_eq_zero_of_not_dvd hop_not2
    · have hne : (2 : ℕ) ≠ p := Ne.symm hp2
      rw [Finsupp.single_apply, ite_eq_right hne, add_zero] at hf
      by_cases hgt : 2 < p
      · simp [hgt, hf]
      · have hp0 : p = 0 ∨ p = 1 := by omega
        rcases hp0 with rfl | rfl <;> simp

lemma oddPart_odd {x : ℕ} (hx : x ≠ 0) : Odd (oddPart x) := by
  rw [oddPart_eq_roughPart_two x hx]
  exact roughPart_odd_of_two_le le_rfl x

lemma oddPart_injOn_primitive {n : ℕ} {A : Finset ℕ} (hprim : IsPrimitive n A) :
    Set.InjOn oddPart A := by
  intro a ha b hb heq
  by_contra hne
  have ha_eq := oddPart_mul_two_pow a
  have hb_eq := oddPart_mul_two_pow b
  rw [heq] at ha_eq
  set ea := a.factorization 2
  set eb := b.factorization 2
  rcases le_or_gt ea eb with hle | hgt
  · have hdvd : a ∣ b := by
      refine ⟨2 ^ (eb - ea), ?_⟩
      calc b = oddPart b * 2 ^ eb := hb_eq.symm
        _ = oddPart b * 2 ^ (ea + (eb - ea)) := by rw [Nat.add_sub_of_le hle]
        _ = oddPart b * 2 ^ ea * 2 ^ (eb - ea) := by rw [pow_add, mul_assoc]
        _ = a * 2 ^ (eb - ea) := by rw [ha_eq]
    exact hprim.2 a ha b hb hne hdvd
  · have hdvd : b ∣ a := by
      refine ⟨2 ^ (ea - eb), ?_⟩
      calc a = oddPart b * 2 ^ ea := ha_eq.symm
        _ = oddPart b * 2 ^ (eb + (ea - eb)) := by rw [Nat.add_sub_of_le hgt.le]
        _ = oddPart b * 2 ^ eb * 2 ^ (ea - eb) := by rw [pow_add, mul_assoc]
        _ = b * 2 ^ (ea - eb) := by rw [hb_eq]
    exact hprim.2 b hb a ha (Ne.symm hne) hdvd

/-- Number of odd integers in `Icc 1 k` equals `(k + 1) / 2`. -/
lemma card_odd_Icc (k : ℕ) : ((Finset.Icc 1 k).filter Odd).card = (k + 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.filter_insert]
    have hnot : k + 1 ∉ (Finset.Icc 1 k).filter Odd := by
      simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    split_ifs with hodd
    · rw [Finset.card_insert_of_notMem hnot, ih]
      obtain ⟨m, hm⟩ := hodd
      omega
    · rw [ih]
      have hev : Even (k + 1) := Nat.not_odd_iff_even.mp hodd
      obtain ⟨m, hm⟩ := hev
      omega

/-- Dyadic chain bound on a single fiber `F = {u * d : 1 ≤ d ≤ n / u}` with `u` odd. -/
lemma card_primitive_inter_roughFiber_le {n u : ℕ} {A : Finset ℕ}
    (hprim : IsPrimitive n A) (hu_odd : Odd u) (hu_pos : 0 < u) :
    (A ∩ (Finset.Icc 1 (n / u)).image (u * ·)).card ≤ (n / u + 1) / 2 := by
  set F := (Finset.Icc 1 (n / u)).image (u * ·)
  have hsub : (A ∩ F).image oddPart ⊆ ((Finset.Icc 1 (n / u)).filter Odd).image (u * ·) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    simp only [Finset.mem_inter] at hx
    obtain ⟨d, hd_mem, rfl⟩ := Finset.mem_image.mp hx.2
    have hd_pos : 0 < d := (Finset.mem_Icc.mp hd_mem).1
    have hd_le : d ≤ n / u := (Finset.mem_Icc.mp hd_mem).2
    have hu_fac : u.factorization 2 = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      intro h2
      obtain ⟨m, hm⟩ := hu_odd
      omega
    have hfac_eq : (u * d).factorization 2 = d.factorization 2 := by
      rw [Nat.factorization_mul hu_pos.ne' hd_pos.ne', Finsupp.add_apply, hu_fac, zero_add]
    have hop_eq : oddPart (u * d) = u * oddPart d := by
      unfold oddPart
      rw [hfac_eq, Nat.mul_div_assoc u (Nat.ordProj_dvd d 2)]
    rw [hop_eq]
    refine Finset.mem_image.mpr ⟨oddPart d, Finset.mem_filter.mpr ⟨?_, oddPart_odd hd_pos.ne'⟩, rfl⟩
    have hod_le : oddPart d ≤ d := Nat.div_le_self d _
    have hod_pos : 0 < oddPart d := by
      by_contra h0
      push Not at h0
      have hz : oddPart d = 0 := Nat.eq_zero_of_le_zero h0
      have hmul := oddPart_mul_two_pow d
      rw [hz, zero_mul] at hmul
      exact hd_pos.ne' hmul.symm
    exact Finset.mem_Icc.mpr ⟨hod_pos, hod_le.trans hd_le⟩
  have hinj : Set.InjOn oddPart (A ∩ F : Finset ℕ) :=
    (oddPart_injOn_primitive hprim).mono (by intro x hx; exact (Finset.mem_inter.mp hx).1)
  calc (A ∩ F).card
      = ((A ∩ F).image oddPart).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (((Finset.Icc 1 (n / u)).filter Odd).image (u * ·)).card := Finset.card_le_card hsub
    _ ≤ ((Finset.Icc 1 (n / u)).filter Odd).card := Finset.card_image_le
    _ = (n / u + 1) / 2 := card_odd_Icc (n / u)

/-! ## Multi-Scale Rough Fibers -/

/-- Construct a `Fiber n` rooted at `u` (`2 ≤ u ≤ n`) with elements `{u * d : 1 ≤ d ≤ n / u}`
and dyadic weight `(n / u + 1) / 2`. -/
def mkRoughFiber (n u : ℕ) (hu2 : 2 ≤ u) (hun : u ≤ n) : Fiber n where
  root := u
  elems := (Finset.Icc 1 (n / u)).image (u * ·)
  weight := (n / u + 1) / 2
  root_mem := by
    refine Finset.mem_image.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, ?_⟩, mul_one u⟩
    exact Nat.div_pos hun (by omega)
  elems_sub := by
    intro y hy
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hy
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hdn : d ≤ n / u := (Finset.mem_Icc.mp hd).2
    refine Finset.mem_Icc.mpr ⟨by nlinarith, ?_⟩
    exact (Nat.mul_le_mul_left u hdn).trans (Nat.mul_div_le n u)
  root_dvd := by
    intro y hy
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hy
    exact dvd_mul_right u d
  upward_closed := by
    intro y hy hdvd
    obtain ⟨d, rfl⟩ := hdvd
    have hy2 : 2 ≤ u * d := (Finset.mem_Icc.mp hy).1
    have hyn : u * d ≤ n := (Finset.mem_Icc.mp hy).2
    have hd1 : 1 ≤ d := by nlinarith
    have hdn : d ≤ n / u := (Nat.le_div_iff_mul_le (by omega : 0 < u)).mpr (by rwa [mul_comm])
    exact Finset.mem_image.mpr ⟨d, Finset.mem_Icc.mpr ⟨hd1, hdn⟩, rfl⟩

/-- A root pair `(j, u)` belongs to the kept multi-scale root set iff `j < Ps.length`,
`u ∈ Icc 2 n` is `Ps[j]`-rough, `n < u * nextPrime (Ps[j])`, `u * K_min ≤ n`, and
no larger scale `ℓ > j` is active on `u`. -/
def isKeptRoot (n : ℕ) (Ps : List ℕ) (K_min : ℕ) (ju : ℕ × ℕ) : Prop :=
  ∃ (hj : ju.1 < Ps.length),
    let P := Ps[ju.1]
    let u := ju.2
    2 ≤ u ∧ u * K_min ≤ n ∧
    roughPart P u = u ∧
    n < u * nextPrime P ∧
    ∀ ℓ, ju.1 < ℓ → ∀ (hℓ : ℓ < Ps.length),
      roughPart Ps[ℓ] u * nextPrime Ps[ℓ] ≤ n

/-- Finset of all kept multi-scale root pairs `(j, u)`. -/
def keptRootSet (n : ℕ) (Ps : List ℕ) (K_min : ℕ) : Finset (ℕ × ℕ) :=
  open scoped Classical in
  ((Finset.range Ps.length) ×ˢ (Finset.Icc 2 n)).filter (isKeptRoot n Ps K_min)

lemma mem_keptRootSet {n : ℕ} {Ps : List ℕ} {K_min : ℕ} (hK : 1 ≤ K_min) {ju : ℕ × ℕ} :
    ju ∈ keptRootSet n Ps K_min ↔ isKeptRoot n Ps K_min ju := by
  classical
  simp only [keptRootSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    obtain ⟨hj, h2, hmul, _, _, _⟩ := h
    exact ⟨hj, h2, by nlinarith⟩

/-- For any element `x` in the rough fiber of a kept root `(j, u)`, `j` is uniquely determined
as the largest active scale of `x`, and `u = roughPart (Ps[j]) x`. -/
lemma roughFiber_unique_owner {n : ℕ} {Ps : List ℕ} {K_min : ℕ}
    (hmono : Ps.Pairwise (· < ·))
    {j1 j2 u1 u2 x : ℕ}
    (h1 : isKeptRoot n Ps K_min (j1, u1))
    (h2 : isKeptRoot n Ps K_min (j2, u2))
    (hx1 : x ∈ (Finset.Icc 1 (n / u1)).image (u1 * ·))
    (hx2 : x ∈ (Finset.Icc 1 (n / u2)).image (u2 * ·)) :
    j1 = j2 ∧ u1 = u2 := by
  obtain ⟨hj1, hu1_2, hu1_K, hu1_r, hu1_big, hu1_top⟩ := h1
  obtain ⟨hj2, hu2_2, hu2_K, hu2_r, hu2_big, hu2_top⟩ := h2
  obtain ⟨d1, hd1_mem, rfl⟩ := Finset.mem_image.mp hx1
  obtain ⟨d2, hd2_mem, heqx⟩ := Finset.mem_image.mp hx2
  have hd1_pos : 0 < d1 := (Finset.mem_Icc.mp hd1_mem).1
  have hd1_le : d1 ≤ n / u1 := (Finset.mem_Icc.mp hd1_mem).2
  have hd2_pos : 0 < d2 := (Finset.mem_Icc.mp hd2_mem).1
  have hd2_le : d2 ≤ n / u2 := (Finset.mem_Icc.mp hd2_mem).2
  -- d1 < nextPrime Ps[j1] and d2 < nextPrime Ps[j2]
  have hd1_lt : d1 < nextPrime Ps[j1] := by
    have hmul : u1 * d1 ≤ n := (Nat.mul_le_mul_left u1 hd1_le).trans (Nat.mul_div_le n u1)
    nlinarith
  have hd2_lt : d2 < nextPrime Ps[j2] := by
    have hmul : u2 * d2 ≤ n := (Nat.mul_le_mul_left u2 hd2_le).trans (Nat.mul_div_le n u2)
    nlinarith
  have h_eq1 : roughPart Ps[j1] u1 = u1 := hu1_r
  have h_eq2 : roughPart Ps[j2] u2 = u2 := hu2_r
  have hr1 : roughPart Ps[j1] (u1 * d1) = u1 := by
    rw [roughPart_eq_of_eq_mul_of_lt_next (by omega) hd1_pos.ne'
          (fun p hp hPp => nextPrime_le_of_prime hp hPp) hd1_lt, h_eq1]
  have hr2 : roughPart Ps[j2] (u2 * d2) = u2 := by
    rw [roughPart_eq_of_eq_mul_of_lt_next (by omega) hd2_pos.ne'
          (fun p hp hPp => nextPrime_le_of_prime hp hPp) hd2_lt, h_eq2]
  have hjeq : j1 = j2 := by
    rcases lt_trichotomy j1 j2 with hlt | heq | hgt
    · have hP_le : Ps[j1] ≤ Ps[j2] := (List.pairwise_iff_getElem.mp hmono j1 j2 hj1 hj2 hlt).le
      have h_eq : roughPart Ps[j2] u1 = u2 := by
        rw [← hr1, roughPart_of_roughPart_le hP_le, ← heqx, hr2]
      have htop := hu1_top j2 hlt hj2
      rw [h_eq] at htop
      exact absurd hu2_big (not_lt_of_ge htop)
    · exact heq
    · have hP_le : Ps[j2] ≤ Ps[j1] := (List.pairwise_iff_getElem.mp hmono j2 j1 hj2 hj1 hgt).le
      have h_eq : roughPart Ps[j1] u2 = u1 := by
        rw [← hr2, roughPart_of_roughPart_le hP_le, heqx, hr1]
      have htop := hu2_top j1 hgt hj1
      rw [h_eq] at htop
      exact absurd hu1_big (not_lt_of_ge htop)
  subst hjeq
  have hueq : u1 = u2 := by
    rw [← hr1, ← heqx, hr2]
  exact ⟨rfl, hueq⟩

/-- Safe constructor for `Fiber n` from a kept root assuming `1 ≤ K_min`. -/
def mkKeptFiber (n : ℕ) (Ps : List ℕ) (K_min : ℕ) (hK : 1 ≤ K_min)
    (ju : ℕ × ℕ) (h : isKeptRoot n Ps K_min ju) : Fiber n :=
  mkRoughFiber n ju.2 h.choose_spec.1 (by
    have := h.choose_spec.2.1
    nlinarith)

lemma mkKeptFiber_root {n : ℕ} {Ps : List ℕ} {K_min : ℕ} (hK : 1 ≤ K_min)
    {ju : ℕ × ℕ} (h : isKeptRoot n Ps K_min ju) :
    (mkKeptFiber n Ps K_min hK ju h).root = ju.2 := rfl

lemma mkKeptFiber_elems {n : ℕ} {Ps : List ℕ} {K_min : ℕ} (hK : 1 ≤ K_min)
    {ju : ℕ × ℕ} (h : isKeptRoot n Ps K_min ju) :
    (mkKeptFiber n Ps K_min hK ju h).elems = (Finset.Icc 1 (n / ju.2)).image (ju.2 * ·) := rfl

lemma mkKeptFiber_weight {n : ℕ} {Ps : List ℕ} {K_min : ℕ} (hK : 1 ≤ K_min)
    {ju : ℕ × ℕ} (h : isKeptRoot n Ps K_min ju) :
    (mkKeptFiber n Ps K_min hK ju h).weight = (n / ju.2 + 1) / 2 := rfl

lemma mkKeptFiber_weight_le {n : ℕ} {Ps : List ℕ} {K_min W : ℕ} (hK : 1 ≤ K_min)
    (hW : ∀ P ∈ Ps, nextPrime P ≤ W)
    {ju : ℕ × ℕ} (h : isKeptRoot n Ps K_min ju) :
    (mkKeptFiber n Ps K_min hK ju h).weight ≤ W := by
  obtain ⟨hj, hu2, _, _, hu_big, _⟩ := h
  show (n / ju.2 + 1) / 2 ≤ W
  have hQ : n / ju.2 < nextPrime Ps[ju.1] := by
    have := Nat.mul_div_le n ju.2
    nlinarith
  have hQW : nextPrime Ps[ju.1] ≤ W := hW Ps[ju.1] (List.getElem_mem hj)
  exact le_trans (Nat.div_le_div_right (by omega : n / ju.2 + 1 ≤ nextPrime Ps[ju.1])) (by omega)

lemma mkKeptFiber_card_ge {n : ℕ} {Ps : List ℕ} {K_min : ℕ} (hK : 1 ≤ K_min)
    {ju : ℕ × ℕ} (h : isKeptRoot n Ps K_min ju) :
    K_min ≤ (mkKeptFiber n Ps K_min hK ju h).elems.card := by
  obtain ⟨_, hu2, huK, _, _, _⟩ := h
  show K_min ≤ ((Finset.Icc 1 (n / ju.2)).image (ju.2 * ·)).card
  rw [Finset.card_image_of_injective _ (mul_right_injective₀ (by omega))]
  simp only [Nat.card_Icc]
  have hdiv : K_min ≤ n / ju.2 := (Nat.le_div_iff_mul_le (by omega)).mpr (by rwa [mul_comm])
  omega

/-- List of all kept multi-scale fibers, sorted by decreasing weight. -/
def multiScaleFibers (n : ℕ) (Ps : List ℕ) (K_min : ℕ) (hK : 1 ≤ K_min) : List (Fiber n) :=
  let pairs := (keptRootSet n Ps K_min).attach.toList.map fun x =>
    mkKeptFiber n Ps K_min hK x.1 ((mem_keptRootSet hK).mp x.2)
  pairs.mergeSort (fun f g => decide (g.weight ≤ f.weight))

lemma multiScaleFibers_pairwise_disjoint {n : ℕ} {Ps : List ℕ} {K_min : ℕ}
    (hK : 1 ≤ K_min) (hmono : Ps.Pairwise (· < ·)) :
    (multiScaleFibers n Ps K_min hK).Pairwise (fun f g => Disjoint f.elems g.elems) := by
  unfold multiScaleFibers
  set raw := (keptRootSet n Ps K_min).attach.toList.map fun x =>
    mkKeptFiber n Ps K_min hK x.1 ((mem_keptRootSet hK).mp x.2)
  have hperm := List.mergeSort_perm raw (fun f g => decide (g.weight ≤ f.weight))
  rw [hperm.pairwise_iff (fun {_ _} h => h.symm)]
  have hnodup : (keptRootSet n Ps K_min).attach.toList.Nodup := Finset.nodup_toList _
  refine List.pairwise_map.mpr ?_
  refine hnodup.imp_of_mem ?_
  intro x y _ _ hne
  rw [Finset.disjoint_left]
  intro z hz1 hz2
  have heq := roughFiber_unique_owner hmono ((mem_keptRootSet hK).mp x.2) ((mem_keptRootSet hK).mp y.2) hz1 hz2
  apply hne
  apply Subtype.ext
  exact Prod.ext heq.1 heq.2

lemma multiScaleFibers_pairwise_sorted {n : ℕ} {Ps : List ℕ} {K_min : ℕ} (hK : 1 ≤ K_min) :
    (multiScaleFibers n Ps K_min hK).Pairwise (fun f g => g.weight ≤ f.weight) := by
  unfold multiScaleFibers
  set raw := (keptRootSet n Ps K_min).attach.toList.map fun x =>
    mkKeptFiber n Ps K_min hK x.1 ((mem_keptRootSet hK).mp x.2)
  have h := List.pairwise_mergeSort
    (le := fun (f g : Fiber n) => decide (g.weight ≤ f.weight))
    (by intro a b c hab hbc; simp only [decide_eq_true_eq] at hab hbc ⊢; omega)
    (by intro a b; by_cases h : b.weight ≤ a.weight <;> simp [h]; omega)
    raw
  exact h.imp fun {a b} hab => of_decide_eq_true hab

lemma multiScaleFibers_length_mul_le {n : ℕ} {Ps : List ℕ} {K_min : ℕ}
    (hK : 1 ≤ K_min) (hmono : Ps.Pairwise (· < ·)) :
    (multiScaleFibers n Ps K_min hK).length * K_min ≤ n := by
  set F := multiScaleFibers n Ps K_min hK
  have hdisj : F.Pairwise (fun f g => Disjoint f.elems g.elems) :=
    multiScaleFibers_pairwise_disjoint hK hmono
  have hge : ∀ f ∈ F, K_min ≤ f.elems.card := by
    intro f hf
    have hperm := List.mergeSort_perm
      ((keptRootSet n Ps K_min).attach.toList.map fun x =>
        mkKeptFiber n Ps K_min hK x.1 ((mem_keptRootSet hK).mp x.2))
      (fun (f g : Fiber n) => decide (g.weight ≤ f.weight))
    have hf' := hperm.mem_iff.mp hf
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hf'
    exact mkKeptFiber_card_ge hK ((mem_keptRootSet hK).mp x.2)
  have hsub : ∀ f ∈ F, f.elems ⊆ Finset.Icc 1 n := by
    intro f _ x hx
    have hx' := f.elems_sub hx
    simp only [Finset.mem_Icc] at hx' ⊢
    omega
  have hmem_foldr : ∀ (L : List (Fiber n)) (x : ℕ),
      x ∈ L.foldr (fun (f : Fiber n) s => f.elems ∪ s) ∅ ↔ ∃ f ∈ L, x ∈ f.elems := by
    intro L x
    induction L with
    | nil => simp
    | cons a as ih =>
      simp [List.foldr_cons, Finset.mem_union, ih]
  have hsum_le : ∀ (L : List (Fiber n)),
      L.Pairwise (fun f g => Disjoint f.elems g.elems) →
      (L.map (fun (f : Fiber n) => f.elems.card)).sum ≤ (L.foldr (fun (f : Fiber n) s => f.elems ∪ s) ∅).card := by
    intro L hL
    induction L with
    | nil => simp
    | cons a as ih =>
      have ha_disj : ∀ b ∈ as, Disjoint a.elems b.elems := (List.pairwise_cons.mp hL).1
      have has_disj := (List.pairwise_cons.mp hL).2
      have hd : Disjoint a.elems (as.foldr (fun (f : Fiber n) s => f.elems ∪ s) ∅) := by
        rw [Finset.disjoint_left]
        intro x hxa hxs
        obtain ⟨b, hb, hxb⟩ := (hmem_foldr as x).mp hxs
        exact Finset.disjoint_left.mp (ha_disj b hb) hxa hxb
      simp only [List.map_cons, List.sum_cons, List.foldr_cons, Finset.card_union_of_disjoint hd]
      exact Nat.add_le_add_left (ih has_disj) _
  have hunion_sub : F.foldr (fun (f : Fiber n) s => f.elems ∪ s) ∅ ⊆ Finset.Icc 1 n := by
    intro x hx
    obtain ⟨f, hf, hxf⟩ := (hmem_foldr F x).mp hx
    exact hsub f hf hxf
  have hlen_le : ∀ (L : List (Fiber n)),
      (∀ f ∈ L, K_min ≤ f.elems.card) →
      L.length * K_min ≤ (L.map (fun (f : Fiber n) => f.elems.card)).sum := by
    intro L hL
    induction L with
    | nil => simp
    | cons a as ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons, add_mul, one_mul]
      have h1 := hL a List.mem_cons_self
      have h2 := ih (fun f hf => hL f (List.mem_cons_of_mem a hf))
      omega
  calc F.length * K_min
      ≤ (F.map (fun (f : Fiber n) => f.elems.card)).sum := hlen_le F hge
    _ ≤ (F.foldr (fun (f : Fiber n) s => f.elems ∪ s) ∅).card := hsum_le F hdisj
    _ ≤ (Finset.Icc 1 n).card := Finset.card_le_card hunion_sub
    _ = n := by simp

lemma mem_multiScaleFibers_iff {n : ℕ} {Ps : List ℕ} {K_min : ℕ} (hK : 1 ≤ K_min) {f : Fiber n} :
    f ∈ multiScaleFibers n Ps K_min hK ↔
      ∃ (ju : ℕ × ℕ) (h : isKeptRoot n Ps K_min ju),
        f = mkKeptFiber n Ps K_min hK ju h := by
  unfold multiScaleFibers
  set raw := (keptRootSet n Ps K_min).attach.toList.map fun x =>
    mkKeptFiber n Ps K_min hK x.1 ((mem_keptRootSet hK).mp x.2)
  have hperm := List.mergeSort_perm raw (fun (f g : Fiber n) => decide (g.weight ≤ f.weight))
  rw [hperm.mem_iff]
  constructor
  · intro hf
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hf
    exact ⟨x.1, (mem_keptRootSet hK).mp x.2, rfl⟩
  · rintro ⟨ju, h, rfl⟩
    refine List.mem_map.mpr ⟨⟨ju, (mem_keptRootSet hK).mpr h⟩, ?_, rfl⟩
    exact Finset.mem_toList.mpr (Finset.mem_attach _ _)

lemma multiScaleFibers_odd_roots {n : ℕ} {Ps : List ℕ} {K_min : ℕ} (hK : 1 ≤ K_min)
    (hP2 : ∀ P ∈ Ps, 2 ≤ P) :
    ∀ f ∈ multiScaleFibers n Ps K_min hK, Odd f.root := by
  intro f hf
  obtain ⟨ju, h, rfl⟩ := (mem_multiScaleFibers_iff hK).mp hf
  obtain ⟨hj, _, _, hr, _, _⟩ := h
  show Odd ju.2
  rw [← hr]
  exact roughPart_odd_of_two_le (hP2 Ps[ju.1] (List.getElem_mem hj)) ju.2

lemma multiScaleFibers_weight_le {n : ℕ} {Ps : List ℕ} {K_min W : ℕ} (hK : 1 ≤ K_min)
    (hW : ∀ P ∈ Ps, nextPrime P ≤ W) :
    ∀ f ∈ multiScaleFibers n Ps K_min hK, f.weight ≤ W := by
  intro f hf
  obtain ⟨ju, h, rfl⟩ := (mem_multiScaleFibers_iff hK).mp hf
  exact mkKeptFiber_weight_le hK hW h

lemma multiScaleFibers_card_inter_le_weight {n : ℕ} {Ps : List ℕ} {K_min : ℕ} (hK : 1 ≤ K_min)
    (hP2 : ∀ P ∈ Ps, 2 ≤ P)
    {A : Finset ℕ} (hprim : IsPrimitive n A) :
    ∀ f ∈ multiScaleFibers n Ps K_min hK, (A ∩ f.elems).card ≤ f.weight := by
  intro f hf
  obtain ⟨ju, h, rfl⟩ := (mem_multiScaleFibers_iff hK).mp hf
  have hodd : Odd ju.2 := multiScaleFibers_odd_roots hK hP2 _ hf
  have hpos : 0 < ju.2 := by obtain ⟨_, h2, _⟩ := h; omega
  exact card_primitive_inter_roughFiber_le hprim hodd hpos

/-! ## Scaling a Child Fiber Inside a Parent Fiber -/

/-- Scale a fiber `f` of `{2, ..., n / u}` by `u` to obtain a fiber of `{2, ..., n}`
contained inside the parent fiber `F(u)`. -/
def scaleFiber (n u : ℕ) (hu : 1 ≤ u) (f : Fiber (n / u)) : Fiber n where
  root := u * f.root
  elems := f.elems.image (u * ·)
  weight := f.weight
  root_mem := Finset.mem_image.mpr ⟨f.root, f.root_mem, rfl⟩
  elems_sub := by
    intro y hy
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hy
    have hd_icc := f.elems_sub hd
    have hd2 : 2 ≤ d := (Finset.mem_Icc.mp hd_icc).1
    have hdn : d ≤ n / u := (Finset.mem_Icc.mp hd_icc).2
    exact Finset.mem_Icc.mpr ⟨by exact le_trans hd2 (Nat.le_mul_of_pos_left d (by omega)),
      (Nat.mul_le_mul_left u hdn).trans (Nat.mul_div_le n u)⟩
  root_dvd := by
    intro y hy
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hy
    exact mul_dvd_mul_left u (f.root_dvd d hd)
  upward_closed := by
    intro y hy hdvd
    obtain ⟨q, rfl⟩ := hdvd
    have hy2 : 2 ≤ u * f.root * q := (Finset.mem_Icc.mp hy).1
    have hyn : u * f.root * q ≤ n := (Finset.mem_Icc.mp hy).2
    have hq1 : 1 ≤ q := by
      by_contra h0; push Not at h0
      have : q = 0 := by omega
      subst this; simp at hy2
    have hf2 : 2 ≤ f.root := (Finset.mem_Icc.mp (f.elems_sub f.root_mem)).1
    have hmul : u * (f.root * q) ≤ n := by rwa [← mul_assoc]
    have hdiv : f.root * q ≤ n / u := (Nat.le_div_iff_mul_le (by omega : 0 < u)).mpr (by rwa [mul_comm])
    have hmem : f.root * q ∈ f.elems :=
      f.upward_closed (f.root * q) (Finset.mem_Icc.mpr ⟨by exact le_trans hf2 (Nat.le_mul_of_pos_right _ (by omega)), hdiv⟩) (dvd_mul_right _ _)
    exact Finset.mem_image.mpr ⟨f.root * q, hmem, by ring⟩

lemma scaleFiber_elems_sub_parent {n u : ℕ} (hu : 1 ≤ u) (f : Fiber (n / u)) :
    (scaleFiber n u hu f).elems ⊆ (Finset.Icc 1 (n / u)).image (u * ·) := by
  intro y hy
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hy
  have hd_icc := f.elems_sub hd
  exact Finset.mem_image.mpr ⟨d, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hd_icc).1; omega,
    (Finset.mem_Icc.mp hd_icc).2⟩, rfl⟩

lemma scaleFiber_disjoint_of_disjoint {n u : ℕ} (hu : 1 ≤ u) {f g : Fiber (n / u)}
    (hd : Disjoint f.elems g.elems) :
    Disjoint (scaleFiber n u hu f).elems (scaleFiber n u hu g).elems := by
  rw [Finset.disjoint_left]
  intro y h1 h2
  obtain ⟨d1, hd1, rfl⟩ := Finset.mem_image.mp h1
  obtain ⟨d2, hd2, heq⟩ := Finset.mem_image.mp h2
  have hdeq : d1 = d2 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < u) heq.symm
  exact Finset.disjoint_left.mp hd hd1 (hdeq ▸ hd2)

end

end Erdos872
