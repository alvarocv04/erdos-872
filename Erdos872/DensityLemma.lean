import Erdos872.RoughFibers
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Monotone

/-!
# Unconditional Multi-Scale Density Lemma

This module proves unconditionally inside Lean 4 (zero integrals, zero custom axioms) that
for any `δ > 0` and `K_min ≥ 2`, there exist finitely many strictly increasing primes
`Ps = [P₁, ..., P_M]` (with `2 ≤ P_i`), a weight cap `W_max`, and a threshold `N₀` such that
for every `n ≥ N₀`, the kept multi-scale rough fibers `multiScaleFibers n Ps K_min` cover all
but at most `δ * n` elements of `{1, ..., n}`.
-/

namespace Erdos872

noncomputable section

open Real Finset BigOperators Chebyshev
open Nat (primesLE primesLE_eq_filter_range)
open scoped Nat

/-! ## Section 1: Elementary Mertens Bounds -/

/-- For a prime `p`, `p - 1` times the `p`-adic valuation of `n!` is at most `n`. -/
lemma mul_padicValNat_factorial_le (p n : ℕ) (hp : p.Prime) :
    (p - 1) * padicValNat p n ! ≤ n := by
  have : Fact p.Prime := ⟨hp⟩
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h0 : n = 0
    · subst h0; simp
    · have hq_lt : n / p < n := Nat.div_lt_self (Nat.pos_of_ne_zero h0) hp.one_lt
      rw [← padicValNat_mul_div_factorial n, padicValNat_factorial_mul]
      have hih := ih (n / p) hq_lt
      have hmul : p * (n / p) ≤ n := Nat.mul_div_le n p
      have hp1 : 1 ≤ p := hp.one_lt.le
      have : (p - 1) * (padicValNat p (n / p)! + n / p)
          = (p - 1) * padicValNat p (n / p)! + (p - 1) * (n / p) := mul_add _ _ _
      rw [this]
      have h2 : (p - 1) * (n / p) + n / p = p * (n / p) := by
        calc (p - 1) * (n / p) + n / p
            = (p - 1 + 1) * (n / p) := by rw [add_mul, one_mul]
          _ = p * (n / p) := by rw [Nat.sub_add_cancel hp1]
      omega

/-- For a prime `p`, `n / p ≤ padicValNat p n!`. -/
lemma div_le_padicValNat_factorial (p n : ℕ) (hp : p.Prime) :
    n / p ≤ padicValNat p n ! := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← padicValNat_mul_div_factorial n, padicValNat_factorial_mul]
  exact Nat.le_add_left _ _

/-- `∑_{p ≤ n} (log p) / p ≤ log n + log 4` for all `n ≥ 1`. -/
lemma sum_log_div_prime_le (n : ℕ) (hn : 1 ≤ n) :
    ∑ p ∈ primesLE n, log p / (p : ℝ) ≤ log n + log 4 := by
  have hprod_dvd : (∏ p ∈ primesLE n, p ^ (n / p)) ∣ n ! := by
    have hcop : Set.Pairwise (primesLE n : Set ℕ) (fun p q => Nat.Coprime (p ^ (n / p)) (q ^ (n / q))) := by
      intro p hp q hq hne
      have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
      have hq_prime : q.Prime := (Finset.mem_filter.mp hq).2
      exact ((Nat.coprime_primes hp_prime hq_prime).mpr hne).pow _ _
    have hdvd : ∀ p ∈ primesLE n, p ^ (n / p) ∣ n ! := by
      intro p hp
      have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
      exact (hp_prime.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero n)).mpr
        (by rw [Nat.factorization_def _ hp_prime]; exact div_le_padicValNat_factorial p n hp_prime)
    have haux : ∀ s : Finset ℕ,
        (∀ p ∈ s, p.Prime) →
        (∀ p ∈ s, p ^ (n / p) ∣ n !) →
        (∏ p ∈ s, p ^ (n / p)) ∣ n ! := by
      intro s
      induction s using Finset.cons_induction with
      | empty => intro _ _; simp
      | cons a s ha ih =>
        intro hp hd
        have hap : a.Prime := hp a (Finset.mem_cons_self a s)
        have hsp : ∀ p ∈ s, p.Prime := fun p h => hp p (Finset.mem_cons_of_mem h)
        have hcop_a : Nat.Coprime (a ^ (n / a)) (∏ p ∈ s, p ^ (n / p)) := by
          refine Nat.Coprime.prod_right fun p hp' => ?_
          have hne : a ≠ p := fun h => ha (h ▸ hp')
          exact ((Nat.coprime_primes hap (hsp p hp')).mpr hne).pow _ _
        rw [Finset.prod_cons]
        exact hcop_a.mul_dvd_of_dvd_of_dvd (hd a (Finset.mem_cons_self a s))
          (ih hsp fun p h => hd p (Finset.mem_cons_of_mem h))
    exact haux (primesLE n) (fun p hp => (Finset.mem_filter.mp hp).2) hdvd
  have hprod_le_fac : ∏ p ∈ primesLE n, p ^ (n / p) ≤ n ! :=
    Nat.le_of_dvd (Nat.factorial_pos n) hprod_dvd
  have hfac_le_pow : ∀ m : ℕ, m ! ≤ m ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Nat.factorial_succ, pow_succ']
      exact Nat.mul_le_mul_left (k + 1) (ih.trans (Nat.pow_le_pow_left (Nat.le_succ k) k))
  have hprod_le : (∏ p ∈ primesLE n, p ^ (n / p) : ℕ) ≤ n ^ n := hprod_le_fac.trans (hfac_le_pow n)
  have hprod_pos : (0 : ℝ) < (∏ p ∈ primesLE n, (p : ℝ) ^ (n / p)) := by
    refine Finset.prod_pos fun p hp => ?_
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    exact pow_pos (by exact_mod_cast hp_prime.pos) _
  have hlog_le : ∑ p ∈ primesLE n, (n / p : ℕ) * log p ≤ (n : ℝ) * log n := by
    have h1 : log (∏ p ∈ primesLE n, (p : ℝ) ^ (n / p)) ≤ log ((n : ℝ) ^ n) := by
      refine Real.log_le_log hprod_pos ?_
      exact_mod_cast hprod_le
    rw [Real.log_prod (fun p hp => by
      have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
      exact pow_ne_zero _ (by exact_mod_cast hp_prime.pos.ne'))] at h1
    simp only [Real.log_pow] at h1
    exact h1
  have htheta : ∑ p ∈ primesLE n, log p ≤ log 4 * n := by
    rw [← Chebyshev.theta_eq_sum_primesLE_log n]
    exact Chebyshev.theta_le_log4_mul_x (by positivity)
  have hmul_le : (n : ℝ) * (∑ p ∈ primesLE n, log p / (p : ℝ)) ≤
      (∑ p ∈ primesLE n, (n / p : ℕ) * log p) + ∑ p ∈ primesLE n, log p := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p hp => ?_
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp_prime.pos
    have hlog_nn : 0 ≤ log p := Real.log_nonneg (by exact_mod_cast hp_prime.one_lt.le)
    have hdiv : (n : ℝ) / (p : ℝ) ≤ (n / p : ℕ) + 1 := by
      rw [div_le_iff₀ hp_pos]
      have hlt : n < (n / p + 1) * p := by
        have := Nat.div_add_mod n p
        have := Nat.mod_lt n hp_prime.pos
        nlinarith
      have hle : (n : ℝ) ≤ ((n / p + 1) * p : ℕ) := by exact_mod_cast hlt.le
      push_cast at hle
      linarith
    calc (n : ℝ) * (log p / (p : ℝ))
        = (n : ℝ) / (p : ℝ) * log p := by ring
      _ ≤ ((n / p : ℕ) + 1) * log p := mul_le_mul_of_nonneg_right hdiv hlog_nn
      _ = (n / p : ℕ) * log p + log p := by ring
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hcomb : (n : ℝ) * (∑ p ∈ primesLE n, log p / (p : ℝ)) ≤ (n : ℝ) * (log n + log 4) := by
    linarith
  exact le_of_mul_le_mul_left hcomb hn_pos

/-- Elementary inequality `1 - t ≥ exp(-t - t²)` for `0 ≤ t ≤ 1/2`. -/
lemma one_sub_ge_exp_neg_sub_sq {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    exp (-t - t ^ 2) ≤ 1 - t := by
  let f : ℝ → ℝ := fun x => (1 - x) * exp (x + x ^ 2)
  have hderiv : ∀ x, HasDerivAt f (x * (1 - 2 * x) * exp (x + x ^ 2)) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) x := by
      have := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
      simpa [Pi.sub_def] using this
    have h2 : HasDerivAt (fun x : ℝ => x + x ^ 2) (1 + 2 * x) x := by
      have := (hasDerivAt_id x).add (hasDerivAt_pow 2 x)
      simpa [Pi.add_def, mul_comm] using this
    have h3 : HasDerivAt (fun x : ℝ => exp (x + x ^ 2)) (exp (x + x ^ 2) * (1 + 2 * x)) x :=
      h2.exp
    convert h1.mul h3 using 1
    ring
  have hmono : MonotoneOn f (Set.Icc 0 (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) ?_ ?_ ?_
    · exact fun x _ => (hderiv x).continuousAt.continuousWithinAt
    · exact fun x _ => (hderiv x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hderiv x).deriv]
      have hx0 : 0 ≤ x := (interior_subset hx).1
      have hx1 : x ≤ 1 / 2 := (interior_subset hx).2
      have hfactor : 0 ≤ x * (1 - 2 * x) := mul_nonneg hx0 (by linarith)
      exact mul_nonneg hfactor (exp_pos _).le
  have hf0 : 1 ≤ f t := by
    have := hmono (Set.left_mem_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2)) ⟨ht0, ht1⟩ ht0
    simpa [f] using this
  have hexp_pos : 0 < exp (t + t ^ 2) := exp_pos _
  have hmul : exp (-t - t ^ 2) * exp (t + t ^ 2) = 1 := by
    rw [← exp_add]
    have : -t - t ^ 2 + (t + t ^ 2) = 0 := by ring
    rw [this, exp_zero]
  nlinarith

/-- Discrete summation by parts for `∑_{p ≤ y, p ≥ 3} 1 / p`. -/
lemma sum_inv_primes_le_log_log (y : ℕ) (hy : 3 ≤ y) :
    ∑ p ∈ primesLE y, (1 : ℝ) / p ≤
      log (log y) + (1 / 2 + 1 + 2 * log 4 / log 3 - log (log 3)) := by
  let S : ℕ → ℝ := fun k => ∑ p ∈ primesLE k, log p / (p : ℝ)
  have hstep : ∀ k : ℕ, 3 ≤ k →
      (∑ p ∈ primesLE k, (1 : ℝ) / p) - (∑ p ∈ primesLE (k - 1), (1 : ℝ) / p) =
        (S k - S (k - 1)) / log k := by
    intro k hk
    have hlog_pos : 0 < log k := Real.log_pos (by exact_mod_cast (show 1 < k by omega))
    by_cases hpk : k.Prime
    · have hsub : primesLE k = insert k (primesLE (k - 1)) := by
        ext p; simp only [primesLE_eq_filter_range, Finset.mem_filter, Finset.mem_range,
          Finset.mem_insert]
        constructor
        · intro ⟨hp1, hp2⟩
          by_cases h : p = k
          · exact Or.inl h
          · exact Or.inr ⟨by omega, hp2⟩
        · rintro (rfl | ⟨hp1, hp2⟩)
          · exact ⟨Nat.lt_succ_self _, hpk⟩
          · exact ⟨by omega, hp2⟩
      have hnot : k ∉ primesLE (k - 1) := by
        simp only [primesLE_eq_filter_range, Finset.mem_filter, Finset.mem_range]; omega
      simp only [S, hsub, Finset.sum_insert hnot]
      field_simp [hlog_pos.ne']
      ring
    · have heq : primesLE k = primesLE (k - 1) := by
        ext p; simp only [primesLE_eq_filter_range, Finset.mem_filter, Finset.mem_range]
        constructor
        · intro ⟨hp1, hp2⟩
          refine ⟨?_, hp2⟩
          have : p ≠ k := fun h => hpk (h ▸ hp2)
          omega
        · intro ⟨hp1, hp2⟩; exact ⟨by omega, hp2⟩
      simp [S, heq]
  have hsbp : ∀ m : ℕ, 3 ≤ m →
      ∑ p ∈ primesLE m, (1 : ℝ) / p =
        (1 / 2) + (S m / log m - S 2 / log 3) +
        ∑ k ∈ Finset.Ico 3 m, S k * (1 / log k - 1 / log (k + 1 : ℕ)) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      have h2 : ∑ p ∈ primesLE 2, (1 : ℝ) / p = 1 / 2 := by
        have : primesLE 2 = {2} := by decide
        rw [this]; norm_num
      have hst := hstep 3 le_rfl
      have hsub2 : (3 - 1 : ℕ) = 2 := rfl
      rw [hsub2, h2] at hst
      simp only [Finset.Ico_self, Finset.sum_empty, add_zero]
      push_cast at hst ⊢
      rw [sub_div] at hst
      linarith
    | succ m hm ih =>
      have hst := hstep (m + 1) (by omega)
      simp only [Nat.add_sub_cancel] at hst
      have hico : Finset.Ico 3 (m + 1) = insert m (Finset.Ico 3 m) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnot : m ∉ Finset.Ico 3 m := by simp
      rw [hico, Finset.sum_insert hnot]
      have h1 : S (m + 1) / log ((m + 1 : ℕ) : ℝ) - S m / log (m : ℝ) +
          S m * (1 / log (m : ℝ) - 1 / log ((m + 1 : ℕ) : ℝ)) =
          (S (m + 1) - S m) / log ((m + 1 : ℕ) : ℝ) := by
        ring
      have hsum_eq : ∑ p ∈ primesLE (m + 1), (1 : ℝ) / p =
          (∑ p ∈ primesLE m, (1 : ℝ) / p) + (S (m + 1) - S m) / log ((m + 1 : ℕ) : ℝ) := by
        linarith
      rw [hsum_eq, ih]
      push_cast at h1 ⊢
      linarith
  have hlog3_pos : 0 < log 3 := Real.log_pos (by norm_num)
  have hlogy_pos : 0 < log y := Real.log_pos (by exact_mod_cast (show 1 < y by omega))
  have hSy : S y / log y ≤ 1 + log 4 / log 3 := by
    have h1 := sum_log_div_prime_le y (by omega)
    have hlog3_le : log 3 ≤ log y := Real.log_le_log (by norm_num) (by exact_mod_cast hy)
    have hlog4_nn : 0 ≤ log 4 := Real.log_nonneg (by norm_num)
    calc S y / log y
        ≤ (log y + log 4) / log y := div_le_div_of_nonneg_right h1 hlogy_pos.le
      _ = 1 + log 4 / log y := by field_simp [hlogy_pos.ne']
      _ ≤ 1 + log 4 / log 3 := by
          gcongr
  have hS2_nn : 0 ≤ S 2 / log 3 := by
    refine div_nonneg (Finset.sum_nonneg fun p hp => ?_) hlog3_pos.le
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast hp_prime.one_lt.le)) (by positivity)
  have htel_main : ∀ m : ℕ, 3 ≤ m →
      ∑ k ∈ Finset.Ico 3 m, log k * (1 / log k - 1 / log (k + 1 : ℕ)) ≤
        log (log m) - log (log 3) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hico : Finset.Ico 3 (m + 1) = insert m (Finset.Ico 3 m) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnot : m ∉ Finset.Ico 3 m := by simp
      rw [hico, Finset.sum_insert hnot]
      have hlm : 0 < log m := Real.log_pos (by exact_mod_cast (show 1 < m by omega))
      have hlm1 : 0 < log (m + 1 : ℕ) := Real.log_pos (by exact_mod_cast (show 1 < m + 1 by omega))
      have hineq : 1 - (log (m + 1 : ℕ) / log m)⁻¹ ≤ log (log (m + 1 : ℕ) / log m) :=
        Real.one_sub_inv_le_log_of_pos (div_pos hlm1 hlm)
      rw [Real.log_div hlm1.ne' hlm.ne'] at hineq
      have hterm : log m * (1 / log m - 1 / log (m + 1 : ℕ)) =
          1 - (log (m + 1 : ℕ) / log m)⁻¹ := by
        field_simp [hlm.ne', hlm1.ne']
      rw [hterm]
      linarith
  have htel_err : ∀ m : ℕ, 3 ≤ m →
      ∑ k ∈ Finset.Ico 3 m, log 4 * (1 / log k - 1 / log (k + 1 : ℕ)) =
        log 4 * (1 / log 3 - 1 / log m) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hico : Finset.Ico 3 (m + 1) = insert m (Finset.Ico 3 m) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnot : m ∉ Finset.Ico 3 m := by simp
      rw [hico, Finset.sum_insert hnot, ih]
      ring
  have hsum_le : ∑ k ∈ Finset.Ico 3 y, S k * (1 / log k - 1 / log (k + 1 : ℕ)) ≤
      (log (log y) - log (log 3)) + log 4 / log 3 := by
    calc ∑ k ∈ Finset.Ico 3 y, S k * (1 / log k - 1 / log (k + 1 : ℕ))
        ≤ ∑ k ∈ Finset.Ico 3 y, (log k + log 4) * (1 / log k - 1 / log (k + 1 : ℕ)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk3 : 3 ≤ k := (Finset.mem_Ico.mp hk).1
          have hlk : 0 < log k := Real.log_pos (by exact_mod_cast (show 1 < k by omega))
          have hlk1 : log k ≤ log (k + 1 : ℕ) :=
            Real.log_le_log (by exact_mod_cast (show 0 < k by omega)) (by exact_mod_cast Nat.le_succ k)
          have hd_nn : 0 ≤ 1 / log k - 1 / log (k + 1 : ℕ) :=
            sub_nonneg.mpr (one_div_le_one_div_of_le hlk hlk1)
          exact mul_le_mul_of_nonneg_right (sum_log_div_prime_le k (by omega)) hd_nn
      _ = (∑ k ∈ Finset.Ico 3 y, log k * (1 / log k - 1 / log (k + 1 : ℕ))) +
          (∑ k ∈ Finset.Ico 3 y, log 4 * (1 / log k - 1 / log (k + 1 : ℕ))) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ ≤ (log (log y) - log (log 3)) + log 4 * (1 / log 3 - 1 / log y) := by
          rw [htel_err y hy]
          linarith [htel_main y hy]
      _ ≤ (log (log y) - log (log 3)) + log 4 / log 3 := by
          have hlog4_nn : 0 ≤ log 4 := Real.log_nonneg (by norm_num)
          have : log 4 * (1 / log 3 - 1 / log y) ≤ log 4 * (1 / log 3) :=
            mul_le_mul_of_nonneg_left (by linarith [one_div_pos.mpr hlogy_pos]) hlog4_nn
          have heq : log 4 * (1 / log 3) = log 4 / log 3 := by ring
          linarith
  have hbp := hsbp y hy
  rw [hbp]
  have h2div : 2 * log 4 / log 3 = log 4 / log 3 + log 4 / log 3 := by ring
  linarith

/-- Unconditional Mertens lower bound: `∃ c₀ > 0, ∀ y ≥ 3, ∏_{p ≤ y} (1 - 1/p) ≥ c₀ / log y`. -/
theorem prod_one_sub_inv_prime_ge :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ y : ℕ, 3 ≤ y →
      c₀ / log y ≤ ∏ p ∈ primesLE y, (1 - (1 : ℝ) / p) := by
  let C₁ : ℝ := 1 / 2 + 1 + 2 * log 4 / log 3 - log (log 3)
  refine ⟨(1 / 2) * exp (-C₁ - 1 / 2), by positivity, ?_⟩
  intro y hy
  have h2mem : 2 ∈ primesLE y := by
    simp only [primesLE_eq_filter_range, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, Nat.prime_two⟩
  have hsplit : ∏ p ∈ primesLE y, (1 - (1 : ℝ) / p) =
      (1 / 2) * ∏ p ∈ (primesLE y).erase 2, (1 - (1 : ℝ) / p) := by
    rw [← Finset.mul_prod_erase _ _ h2mem]
    norm_num
  have hprod_ge : exp (-(∑ p ∈ (primesLE y).erase 2, ((1 : ℝ) / p + 1 / (p : ℝ) ^ 2))) ≤
      ∏ p ∈ (primesLE y).erase 2, (1 - (1 : ℝ) / p) := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    have haux : ∀ s : Finset ℕ,
        (∀ p ∈ s, exp (-(1 / (p : ℝ) + 1 / (p : ℝ) ^ 2)) ≤ 1 - (1 : ℝ) / p) →
        ∏ p ∈ s, exp (-(1 / (p : ℝ) + 1 / (p : ℝ) ^ 2)) ≤ ∏ p ∈ s, (1 - (1 : ℝ) / p) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => intro _; simp
      | cons a s ha ih =>
        intro hs
        rw [Finset.prod_cons, Finset.prod_cons]
        exact mul_le_mul (hs a (Finset.mem_cons_self a s))
          (ih fun p hp => hs p (Finset.mem_cons_of_mem hp))
          (Finset.prod_nonneg fun _ _ => (exp_pos _).le)
          (le_trans (exp_pos _).le (hs a (Finset.mem_cons_self a s)))
    refine haux _ fun p hp => ?_
    have hne : p ≠ 2 := (Finset.mem_erase.mp hp).1
    have hp_prime : p.Prime := (Finset.mem_filter.mp (Finset.mem_erase.mp hp).2).2
    have hp3 : 3 ≤ p := by have := hp_prime.two_le; omega
    have hle : (1 : ℝ) / p ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (show 2 ≤ p by omega))
    have heq : -(1 / (p : ℝ) + 1 / (p : ℝ) ^ 2) = -(1 / (p : ℝ)) - (1 / (p : ℝ)) ^ 2 := by ring
    rw [heq]
    exact one_sub_ge_exp_neg_sub_sq (by positivity) hle
  have hsum_sq : ∑ p ∈ (primesLE y).erase 2, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / 2 := by
    have hsub : (primesLE y).erase 2 ⊆ Finset.Icc 3 y := by
      intro p hp
      have hne : p ≠ 2 := (Finset.mem_erase.mp hp).1
      have hpf := Finset.mem_filter.mp (Finset.mem_erase.mp hp).2
      have hpr : p < y + 1 := Finset.mem_range.mp hpf.1
      have hp2 : 2 ≤ p := hpf.2.two_le
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have htel : ∀ m : ℕ, 3 ≤ m →
        ∑ k ∈ Finset.Icc 3 m, ((1 : ℝ) / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) = 1 / 2 - 1 / (m : ℝ) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => norm_num
      | succ m hm ih =>
        have hsp : Finset.Icc 3 (m + 1) = insert (m + 1) (Finset.Icc 3 m) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : m + 1 ∉ Finset.Icc 3 m := by simp
        rw [hsp, Finset.sum_insert hnot, ih]
        simp only [Nat.add_sub_cancel]
        ring
    calc ∑ p ∈ (primesLE y).erase 2, (1 : ℝ) / (p : ℝ) ^ 2
        ≤ ∑ k ∈ Finset.Icc 3 y, (1 : ℝ) / (k : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ ∑ k ∈ Finset.Icc 3 y, ((1 : ℝ) / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk3 : 3 ≤ k := (Finset.mem_Icc.mp hk).1
          have hk_pos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
          have hk1_pos : (0 : ℝ) < (k - 1 : ℕ) := by exact_mod_cast (show 0 < k - 1 by omega)
          have hsub_eq : (1 : ℝ) / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ) =
              1 / (((k - 1 : ℕ) : ℝ) * (k : ℝ)) := by
            field_simp [hk_pos.ne', hk1_pos.ne']
            have : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ k)
            linarith
          rw [hsub_eq]
          refine one_div_le_one_div_of_le (mul_pos hk1_pos hk_pos) ?_
          have : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
          nlinarith
      _ = 1 / 2 - 1 / (y : ℝ) := htel y hy
      _ ≤ 1 / 2 := by
          have : (0 : ℝ) ≤ 1 / (y : ℝ) := by positivity
          linarith
  have hsum_lin : ∑ p ∈ (primesLE y).erase 2, (1 : ℝ) / p ≤ log (log y) + C₁ := by
    have h1 := sum_inv_primes_le_log_log y hy
    have hle : ∑ p ∈ (primesLE y).erase 2, (1 : ℝ) / p ≤ ∑ p ∈ primesLE y, (1 : ℝ) / p :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => by positivity)
    dsimp [C₁]
    linarith
  have hlogy_pos : 0 < log y := Real.log_pos (by exact_mod_cast (show 1 < y by omega))
  rw [hsplit]
  have hsum_comb : -(log (log y) + C₁ + 1 / 2) ≤
      -(∑ p ∈ (primesLE y).erase 2, ((1 : ℝ) / p + 1 / (p : ℝ) ^ 2)) := by
    have hdist : ∑ p ∈ (primesLE y).erase 2, ((1 : ℝ) / p + 1 / (p : ℝ) ^ 2) =
        (∑ p ∈ (primesLE y).erase 2, (1 : ℝ) / p) +
        (∑ p ∈ (primesLE y).erase 2, (1 : ℝ) / (p : ℝ) ^ 2) := Finset.sum_add_distrib
    rw [hdist]
    linarith
  have hexp_eq : (1 / 2) * exp (-C₁ - 1 / 2) / log y = (1 / 2) * exp (-(log (log y) + C₁ + 1 / 2)) := by
    have hsub : -(log (log y) + C₁ + 1 / 2) = (-C₁ - 1 / 2) - log (log y) := by ring
    rw [hsub, Real.exp_sub (-C₁ - 1 / 2) (log (log y)), Real.exp_log hlogy_pos]
    ring
  calc (1 / 2) * exp (-C₁ - 1 / 2) / log y
      = (1 / 2) * exp (-(log (log y) + C₁ + 1 / 2)) := hexp_eq
    _ ≤ (1 / 2) * exp (-(∑ p ∈ (primesLE y).erase 2, ((1 : ℝ) / p + 1 / (p : ℝ) ^ 2))) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum_comb) (by norm_num)
    _ ≤ (1 / 2) * ∏ p ∈ (primesLE y).erase 2, (1 - (1 : ℝ) / p) :=
        mul_le_mul_of_nonneg_left hprod_ge (by norm_num)

/-- Divergence of prime reciprocals implies `∏_{p ≤ P} (1 - 1/p)` can be made arbitrarily small. -/
theorem exists_prime_prod_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ P : ℕ, P.Prime ∧ 3 ≤ P ∧ ∏ p ∈ primesLE P, (1 - (1 : ℝ) / p) < ε := by
  let B : ℝ := max 0 (-log ε) + 1
  have hnot_bdd : ¬ ∀ N : ℕ, ∑ p ∈ primesLE N, (1 : ℝ) / p ≤ B := by
    intro hbdd
    refine not_summable_one_div_on_primes ?_
    refine summable_of_sum_le (c := B) (fun n => by
      by_cases hn : n.Prime <;> simp [Set.indicator, hn]) ?_
    intro s
    let N := s.sup id
    calc ∑ n ∈ s, Set.indicator {p | p.Prime} (fun n : ℕ => (1 : ℝ) / n) n
        = ∑ n ∈ s.filter Nat.Prime, (1 : ℝ) / n := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun n _ => ?_
          by_cases hn : n.Prime <;> simp [Set.indicator, hn]
      _ ≤ ∑ p ∈ primesLE N, (1 : ℝ) / p := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro p hp
          obtain ⟨hps, hpp⟩ := Finset.mem_filter.mp hp
          have hle : p ≤ N := Finset.le_sup (f := id) hps
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpp⟩
      _ ≤ B := hbdd N
  push Not at hnot_bdd
  obtain ⟨N, hN⟩ := hnot_bdd
  obtain ⟨P, hPN, hP_prime⟩ := Nat.exists_infinite_primes (max N 3)
  refine ⟨P, hP_prime, le_trans (le_max_right N 3) hPN, ?_⟩
  have hsub : primesLE N ⊆ primesLE P := by
    intro p hp
    have hpf := Finset.mem_filter.mp hp
    have hpr : p < N + 1 := Finset.mem_range.mp hpf.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := le_trans (le_max_left N 3) hPN; omega), hpf.2⟩
  have hsum_gt : -log ε < ∑ p ∈ primesLE P, (1 : ℝ) / p := by
    have hle : ∑ p ∈ primesLE N, (1 : ℝ) / p ≤ ∑ p ∈ primesLE P, (1 : ℝ) / p :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    have : -log ε < B := by dsimp [B]; linarith [le_max_right (0 : ℝ) (-log ε)]
    linarith
  have hprod_le : ∏ p ∈ primesLE P, (1 - (1 : ℝ) / p) ≤ exp (-(∑ p ∈ primesLE P, (1 : ℝ) / p)) := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    have haux : ∀ s : Finset ℕ,
        (∀ p ∈ s, 0 ≤ 1 - (1 : ℝ) / p) →
        ∏ p ∈ s, (1 - (1 : ℝ) / p) ≤ ∏ p ∈ s, exp (-(1 / (p : ℝ))) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => intro _; simp
      | cons a s ha ih =>
        intro hs
        rw [Finset.prod_cons, Finset.prod_cons]
        have hstep : 1 - (1 : ℝ) / a ≤ exp (-(1 / (a : ℝ))) := by
          have := Real.add_one_le_exp (-(1 / (a : ℝ))); linarith
        exact mul_le_mul hstep (ih fun p hp => hs p (Finset.mem_cons_of_mem hp))
          (Finset.prod_nonneg fun p hp => hs p (Finset.mem_cons_of_mem hp))
          (exp_pos _).le
    refine haux _ fun p hp => ?_
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    have : (1 : ℝ) / p ≤ 1 := by
      rw [div_le_one (by exact_mod_cast hp_prime.pos)]
      exact_mod_cast hp_prime.one_lt.le
    linarith
  calc ∏ p ∈ primesLE P, (1 - (1 : ℝ) / p)
      ≤ exp (-(∑ p ∈ primesLE P, (1 : ℝ) / p)) := hprod_le
    _ < exp (-(-log ε)) := Real.exp_lt_exp.mpr (by linarith)
    _ = ε := by rw [neg_neg, Real.exp_log hε]

/-! ## Section 2: Primorials and Periodic Coprime Counting -/

/-- `primorial z` equals `∏ p ∈ primesLE z, p`. -/
lemma primorial_eq_prod_primesLE (z : ℕ) : primorial z = ∏ p ∈ primesLE z, p := rfl

/-- `primorial z` is squarefree and its totient ratio equals `∏ p ∈ primesLE z, (1 - 1/p)`. -/
lemma primorial_totient_div (z : ℕ) :
    ((primorial z).totient : ℝ) / (primorial z : ℝ) =
      ∏ p ∈ primesLE z, (1 - (1 : ℝ) / p) := by
  have htot : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
      (∏ p ∈ s, p).totient = ∏ p ∈ s, (p - 1) := by
    intro s hs
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      have hap : a.Prime := hs a (Finset.mem_cons_self a s)
      have hsp : ∀ p ∈ s, p.Prime := fun p hp => hs p (Finset.mem_cons_of_mem hp)
      have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
        refine Nat.Coprime.prod_right fun p hp => ?_
        have hne : a ≠ p := fun h => ha (h ▸ hp)
        exact (Nat.coprime_primes hap (hsp p hp)).mpr hne
      rw [Finset.prod_cons, Finset.prod_cons, Nat.totient_mul hcop,
          Nat.totient_prime hap, ih hsp]
  have hprimes : ∀ p ∈ primesLE z, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  rw [primorial_eq_prod_primesLE, htot _ hprimes]
  push_cast
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp_prime : p.Prime := hprimes p hp
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp_prime.pos
  rw [Nat.cast_sub hp_prime.one_lt.le, Nat.cast_one]
  field_simp [hp_pos.ne']

/-- `roughPart z d = d` iff every prime factor of `d` is `> z` (for `d > 0`). -/
lemma roughPart_eq_self_iff (z d : ℕ) (hd : 0 < d) :
    roughPart z d = d ↔ ∀ p, p.Prime → p ∣ d → z < p := by
  constructor
  · intro h p hp hpd
    rw [← h] at hpd
    exact roughPart_is_rough z d p (Nat.mem_primeFactors.mpr ⟨hp, hpd, (roughPart_pos z d).ne'⟩)
  · intro hall
    exact roughPart_eq_self_of_rough z d hd.ne' fun p hp =>
      hall p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)

/-- For `d > 0`, `d` is coprime to `primorial z` iff `roughPart z d = d`. -/
lemma coprime_primorial_iff_roughPart_eq {z d : ℕ} (hd : 0 < d) :
    Nat.Coprime d (primorial z) ↔ roughPart z d = d := by
  constructor
  · intro hcop
    rw [roughPart_eq_self_iff z d hd]
    intro p hp hpd
    by_contra hle; push Not at hle
    have hpmem : p ∈ primesLE z :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩
    have hp_dvd_prim : p ∣ primorial z := Finset.dvd_prod_of_mem _ hpmem
    have hgd : p ∣ Nat.gcd d (primorial z) := Nat.dvd_gcd hpd hp_dvd_prim
    rw [hcop.gcd_eq_one] at hgd
    exact hp.not_dvd_one hgd
  · intro hr
    rw [primorial_eq_prod_primesLE]
    refine Nat.Coprime.prod_right fun p hp => ?_
    have hpf := Finset.mem_filter.mp hp
    have hpp : p.Prime := hpf.2
    have hpz : p ≤ z := by have := Finset.mem_range.mp hpf.1; omega
    rw [Nat.coprime_comm]
    refine hpp.coprime_iff_not_dvd.mpr ?_
    intro hpd
    have := (roughPart_eq_self_iff z d hd).mp hr p hpp hpd
    omega

/-- For `d > 0`, `d` is `z`-smooth iff every prime factor of `d` is `≤ z`. -/
lemma smoothPart_eq_self_iff (z d : ℕ) (hd : 0 < d) :
    smoothPart z d = d ↔ ∀ p, p.Prime → p ∣ d → p ≤ z := by
  constructor
  · intro h p hp hpd
    by_contra hgt
    push Not at hgt
    have hf1 := factorization_smoothPart z d p
    rw [h, ite_eq_right (not_le.mpr hgt)] at hf1
    have hpos : 0 < d.factorization p := (hp.dvd_iff_one_le_factorization hd.ne').mp hpd
    omega
  · intro hall
    have hpos_s : smoothPart z d ≠ 0 := (smoothPart_pos z d).ne'
    refine Nat.eq_of_factorization_eq hpos_s hd.ne' fun p => ?_
    rw [factorization_smoothPart]
    by_cases hle : p ≤ z
    · simp [hle]
    · simp only [hle, ↓reduceIte]
      symm
      by_contra hne
      have hpos : 0 < d.factorization p := Nat.pos_of_ne_zero hne
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors (by
        rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hne)
      have hpd : p ∣ d := (hpp.dvd_iff_one_le_factorization hd.ne').mpr hpos
      exact hle (hall p hpp hpd)

/-- Every block `Icc (j * Q + 1) ((j + 1) * Q)` contains exactly `Q.totient` numbers
coprime to `Q`. -/
lemma card_coprime_block (Q j : ℕ) (hQ : 0 < Q) :
    ((Finset.Icc (j * Q + 1) ((j + 1) * Q)).filter (fun d => Nat.Coprime d Q)).card = Q.totient := by
  rw [Nat.totient_eq_card_coprime]
  refine Finset.card_bij (fun d _ => d % Q) ?_ ?_ ?_
  · intro d hd
    have hcop := (Finset.mem_filter.mp hd).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt d hQ), ?_⟩
    rw [Nat.Coprime, Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]
    exact hcop.gcd_eq_one
  · intro d1 hd1 d2 hd2 heq
    have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hd1).1
    have h2 := Finset.mem_Icc.mp (Finset.mem_filter.mp hd2).1
    have hm1 : (j + 1) * Q = j * Q + Q := by ring
    have hq1 : d1 % Q = 0 → d1 = (j + 1) * Q := by
      intro hz
      have hdm : Q * (d1 / Q) + d1 % Q = d1 := Nat.div_add_mod d1 Q
      rw [hz, add_zero] at hdm
      have hge : j < d1 / Q := by nlinarith
      have hle : d1 / Q ≤ j + 1 := by nlinarith
      have heq_q : d1 / Q = j + 1 := by omega
      rw [heq_q] at hdm; linarith
    have hq2 : d2 % Q = 0 → d2 = (j + 1) * Q := by
      intro hz
      have hdm : Q * (d2 / Q) + d2 % Q = d2 := Nat.div_add_mod d2 Q
      rw [hz, add_zero] at hdm
      have hge : j < d2 / Q := by nlinarith
      have hle : d2 / Q ≤ j + 1 := by nlinarith
      have heq_q : d2 / Q = j + 1 := by omega
      rw [heq_q] at hdm; linarith
    by_cases hz : d1 % Q = 0
    · rw [hq1 hz, hq2 (heq ▸ hz)]
    · have hdiv1 : d1 / Q = j := by
        have hdm : Q * (d1 / Q) + d1 % Q = d1 := Nat.div_add_mod d1 Q
        have hlt : d1 % Q < Q := Nat.mod_lt d1 hQ
        have hpos : 0 < d1 % Q := Nat.pos_of_ne_zero hz
        nlinarith
      have hdiv2 : d2 / Q = j := by
        have hz2 : d2 % Q ≠ 0 := heq ▸ hz
        have hdm : Q * (d2 / Q) + d2 % Q = d2 := Nat.div_add_mod d2 Q
        have hlt : d2 % Q < Q := Nat.mod_lt d2 hQ
        have hpos : 0 < d2 % Q := Nat.pos_of_ne_zero hz2
        nlinarith
      have hdm1 : Q * (d1 / Q) + d1 % Q = d1 := Nat.div_add_mod d1 Q
      have hdm2 : Q * (d2 / Q) + d2 % Q = d2 := Nat.div_add_mod d2 Q
      rw [hdiv1] at hdm1
      rw [hdiv2] at hdm2
      omega
  · intro r hr
    obtain ⟨hrr, hrcop⟩ := Finset.mem_filter.mp hr
    have hrl : r < Q := Finset.mem_range.mp hrr
    by_cases hr0 : r = 0
    · subst hr0
      refine ⟨(j + 1) * Q, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith, le_rfl⟩, ?_⟩,
        by simp⟩
      rw [Nat.coprime_zero_right] at hrcop
      simp [hrcop]
    · refine ⟨j * Q + r, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by nlinarith⟩, ?_⟩, ?_⟩
      · have hmod : (j * Q + r) % Q = r := by
          rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hrl]
        rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hmod, Nat.gcd_comm]
        exact hrcop.gcd_eq_one
      · rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hrl]

/-- Count of numbers in `Icc 1 X` coprime to `Q` is within `Q` of `(Q.totient / Q) * X`. -/
lemma card_coprime_Icc_bounds (Q X : ℕ) (hQ : 0 < Q) :
    ((X / Q : ℕ) * Q.totient : ℕ) ≤
      ((Finset.Icc 1 X).filter (fun d => Nat.Coprime d Q)).card ∧
    ((Finset.Icc 1 X).filter (fun d => Nat.Coprime d Q)).card ≤
      (((X / Q + 1 : ℕ) * Q.totient : ℕ)) := by
  have hblocks : ∀ m : ℕ,
      ((Finset.Icc 1 (m * Q)).filter (fun d => Nat.Coprime d Q)).card = m * Q.totient := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hmul : (m + 1) * Q = m * Q + Q := by ring
      have hunion : Finset.Icc 1 ((m + 1) * Q) =
          Finset.Icc 1 (m * Q) ∪ Finset.Icc (m * Q + 1) ((m + 1) * Q) := by
        ext d; simp only [Finset.mem_Icc, Finset.mem_union]
        constructor <;> omega
      have hdisj : Disjoint (Finset.Icc 1 (m * Q)) (Finset.Icc (m * Q + 1) ((m + 1) * Q)) := by
        rw [Finset.disjoint_left]; intro d h1 h2
        simp only [Finset.mem_Icc] at h1 h2; omega
      rw [hunion, Finset.filter_union,
          Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
          ih, card_coprime_block Q m hQ]
      ring
  have hlo : (X / Q) * Q ≤ X := by rw [mul_comm]; exact Nat.mul_div_le X Q
  have hhi : X ≤ (X / Q + 1) * Q := by
    have := Nat.div_add_mod X Q; have := Nat.mod_lt X hQ; nlinarith
  constructor
  · rw [← hblocks (X / Q)]
    refine Finset.card_le_card (Finset.filter_subset_filter _ ?_)
    intro d hd; simp only [Finset.mem_Icc] at hd ⊢; omega
  · rw [← hblocks (X / Q + 1)]
    refine Finset.card_le_card (Finset.filter_subset_filter _ ?_)
    intro d hd; simp only [Finset.mem_Icc] at hd ⊢; omega

lemma card_coprime_Icc_le (Q X : ℕ) (hQ : 0 < Q) :
    (((Finset.Icc 1 X).filter (fun d => Nat.Coprime d Q)).card : ℝ) ≤
      ((Q.totient : ℝ) / Q) * X + Q := by
  have hhi := (card_coprime_Icc_bounds Q X hQ).2
  have hhiR : (((Finset.Icc 1 X).filter (fun d => Nat.Coprime d Q)).card : ℝ) ≤
      ((X / Q : ℕ) : ℝ) * Q.totient + Q.totient := by
    have h1 : (((Finset.Icc 1 X).filter (fun d => Nat.Coprime d Q)).card : ℝ) ≤
        (((X / Q + 1) * Q.totient : ℕ) : ℝ) := by exact_mod_cast hhi
    push_cast at h1; linarith
  have hQ_pos : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hdiv : ((X / Q : ℕ) : ℝ) ≤ (X : ℝ) / Q := by
    rw [le_div_iff₀ hQ_pos]
    exact_mod_cast (show X / Q * Q ≤ X by rw [mul_comm]; exact Nat.mul_div_le X Q)
  have htot_le : (Q.totient : ℝ) ≤ Q := by exact_mod_cast Nat.totient_le Q
  calc (((Finset.Icc 1 X).filter (fun d => Nat.Coprime d Q)).card : ℝ)
      ≤ ((X / Q : ℕ) : ℝ) * Q.totient + Q.totient := hhiR
    _ ≤ ((X : ℝ) / Q) * Q.totient + Q := by nlinarith
    _ = ((Q.totient : ℝ) / Q) * X + Q := by ring

lemma card_coprime_Icc_ge (Q X : ℕ) (hQ : 0 < Q) :
    ((Q.totient : ℝ) / Q) * X - Q ≤
      (((Finset.Icc 1 X).filter (fun d => Nat.Coprime d Q)).card : ℝ) := by
  have hlo := (card_coprime_Icc_bounds Q X hQ).1
  have hloR : ((X / Q : ℕ) : ℝ) * Q.totient ≤
      (((Finset.Icc 1 X).filter (fun d => Nat.Coprime d Q)).card : ℝ) := by
    exact_mod_cast hlo
  have hQ_pos : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hdiv : (X : ℝ) / Q - 1 ≤ ((X / Q : ℕ) : ℝ) := by
    rw [sub_le_iff_le_add, div_le_iff₀ hQ_pos]
    have hlt : X ≤ (X / Q + 1) * Q := by
      have := Nat.div_add_mod X Q; have := Nat.mod_lt X hQ; nlinarith
    have : (X : ℝ) ≤ ((X / Q + 1) * Q : ℕ) := by exact_mod_cast hlt
    push_cast at this; linarith
  have htot_le : (Q.totient : ℝ) ≤ Q := by exact_mod_cast Nat.totient_le Q
  calc ((Q.totient : ℝ) / Q) * X - Q
      ≤ ((Q.totient : ℝ) / Q) * X - Q.totient := by linarith
    _ = ((X : ℝ) / Q - 1) * Q.totient := by ring
    _ ≤ ((X / Q : ℕ) : ℝ) * Q.totient := mul_le_mul_of_nonneg_right hdiv (by positivity)
    _ ≤ (((Finset.Icc 1 X).filter (fun d => Nat.Coprime d Q)).card : ℝ) := hloR

lemma card_coprime_Ioc_ge (Q a b : ℕ) (hQ : 0 < Q) (hab : a ≤ b) :
    ((Q.totient : ℝ) / Q) * (b - a : ℝ) - 2 * Q ≤
      (((Finset.Ioc a b).filter (fun d => Nat.Coprime d Q)).card : ℝ) := by
  have hunion : Finset.Icc 1 b = Finset.Icc 1 a ∪ Finset.Ioc a b := by
    ext d; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.Icc 1 a) (Finset.Ioc a b) := by
    rw [Finset.disjoint_left]; intro d h1 h2
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
  have hcard : ((Finset.Icc 1 b).filter (fun d => Nat.Coprime d Q)).card =
      ((Finset.Icc 1 a).filter (fun d => Nat.Coprime d Q)).card +
      ((Finset.Ioc a b).filter (fun d => Nat.Coprime d Q)).card := by
    rw [hunion, Finset.filter_union,
        Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  have hcardR : (((Finset.Icc 1 b).filter (fun d => Nat.Coprime d Q)).card : ℝ) =
      (((Finset.Icc 1 a).filter (fun d => Nat.Coprime d Q)).card : ℝ) +
      (((Finset.Ioc a b).filter (fun d => Nat.Coprime d Q)).card : ℝ) := by
    exact_mod_cast hcard
  have hge := card_coprime_Icc_ge Q b hQ
  have hle := card_coprime_Icc_le Q a hQ
  linarith

/-- Lower bound on `∑_{1 ≤ d ≤ D, gcd(d, Q) = 1} 1 / d` via periodic block minimums. -/
lemma sum_inv_coprime_ge (Q D : ℕ) (hQ : 0 < Q) :
    ((Q.totient : ℝ) / Q) * log ((D / Q : ℕ) + 1 : ℝ) ≤
      ∑ d ∈ (Finset.Icc 1 D).filter (fun d => Nat.Coprime d Q), (1 : ℝ) / d := by
  have hsum_blocks : ∀ m : ℕ,
      ((Q.totient : ℝ) / Q) * (∑ j ∈ Finset.range m, (1 : ℝ) / (j + 1 : ℝ)) ≤
        ∑ d ∈ (Finset.Icc 1 (m * Q)).filter (fun d => Nat.Coprime d Q), (1 : ℝ) / d := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add]
      have hmul : (m + 1) * Q = m * Q + Q := by ring
      have hunion : Finset.Icc 1 ((m + 1) * Q) =
          Finset.Icc 1 (m * Q) ∪ Finset.Icc (m * Q + 1) ((m + 1) * Q) := by
        ext d; simp only [Finset.mem_Icc, Finset.mem_union]
        constructor <;> rintro (h | h) <;> omega
      have hdisj : Disjoint (Finset.Icc 1 (m * Q)) (Finset.Icc (m * Q + 1) ((m + 1) * Q)) := by
        rw [Finset.disjoint_left]; intro d h1 h2
        simp only [Finset.mem_Icc] at h1 h2; omega
      rw [hunion, Finset.filter_union,
          Finset.sum_union (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
      have hblock : ((Q.totient : ℝ) / Q) * ((1 : ℝ) / (m + 1 : ℝ)) ≤
          ∑ d ∈ (Finset.Icc (m * Q + 1) ((m + 1) * Q)).filter (fun d => Nat.Coprime d Q), (1 : ℝ) / d := by
        calc ((Q.totient : ℝ) / Q) * ((1 : ℝ) / (m + 1 : ℝ))
            = (Q.totient : ℝ) * ((1 : ℝ) / (((m + 1) * Q : ℕ) : ℝ)) := by
              push_cast; field_simp
          _ = ∑ _d ∈ (Finset.Icc (m * Q + 1) ((m + 1) * Q)).filter (fun d => Nat.Coprime d Q),
                (1 : ℝ) / (((m + 1) * Q : ℕ) : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, card_coprime_block Q m hQ]
          _ ≤ ∑ d ∈ (Finset.Icc (m * Q + 1) ((m + 1) * Q)).filter (fun d => Nat.Coprime d Q), (1 : ℝ) / d := by
              refine Finset.sum_le_sum fun d hd => ?_
              have hdi := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
              have hd_pos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
              exact one_div_le_one_div_of_le hd_pos (by exact_mod_cast hdi.2)
      linarith
  have hharm : ∀ m : ℕ, log ((m : ℝ) + 1) ≤ ∑ j ∈ Finset.range m, (1 : ℝ) / (j + 1 : ℝ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have hlog : log (((m : ℝ) + 2) / ((m : ℝ) + 1)) ≤ ((m : ℝ) + 2) / ((m : ℝ) + 1) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hm2 hm1)
      rw [Real.log_div hm2.ne' hm1.ne'] at hlog
      have hfrac : ((m : ℝ) + 2) / ((m : ℝ) + 1) - 1 = (1 : ℝ) / ((m : ℝ) + 1) := by
        field_simp [hm1.ne']; ring
      have heq : ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 := by push_cast; ring
      rw [heq]
      linarith
  have hsub : (Finset.Icc 1 ((D / Q) * Q)).filter (fun d => Nat.Coprime d Q) ⊆
      (Finset.Icc 1 D).filter (fun d => Nat.Coprime d Q) := by
    refine Finset.filter_subset_filter _ ?_
    intro d hd; simp only [Finset.mem_Icc] at hd ⊢
    exact ⟨hd.1, hd.2.trans (by rw [mul_comm]; exact Nat.mul_div_le D Q)⟩
  calc ((Q.totient : ℝ) / Q) * log ((D / Q : ℕ) + 1 : ℝ)
      ≤ ((Q.totient : ℝ) / Q) * (∑ j ∈ Finset.range (D / Q), (1 : ℝ) / (j + 1 : ℝ)) :=
        mul_le_mul_of_nonneg_left (hharm (D / Q)) (by positivity)
    _ ≤ ∑ d ∈ (Finset.Icc 1 ((D / Q) * Q)).filter (fun d => Nat.Coprime d Q), (1 : ℝ) / d :=
        hsum_blocks (D / Q)
    _ ≤ ∑ d ∈ (Finset.Icc 1 D).filter (fun d => Nat.Coprime d Q), (1 : ℝ) / d :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)

/-! ## Section 3: Smooth-Part Markov Tail -/

/-- For every `z ≥ 2` and `η > 0`, there exists `S₀ ≥ 1` such that for ALL `n`,
at most `η * n` elements of `Icc 1 n` have `smoothPart z x > S₀`. -/
lemma exists_smoothPart_tail_bound (z : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ S₀ : ℕ, 1 ≤ S₀ ∧ ∀ n : ℕ,
      (((Finset.Icc 1 n).filter (fun x => S₀ < smoothPart z x)).card : ℝ) ≤ η * n := by
  let Mz : ℝ := ∑ p ∈ primesLE z, log p / ((p : ℝ) - 1)
  have hMz_nn : 0 ≤ Mz := Finset.sum_nonneg fun p hp => by
    have hpp : p.Prime := (Finset.mem_filter.mp hp).2
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    exact div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
  let S₀ : ℕ := Nat.ceil (exp (Mz / η)) + 2
  refine ⟨S₀, by omega, ?_⟩
  intro n
  have hS0_log : Mz / η ≤ log S₀ := by
    have h1 : exp (Mz / η) ≤ (S₀ : ℝ) := by
      have hc := Nat.le_ceil (exp (Mz / η))
      dsimp [S₀]; push_cast; linarith
    calc Mz / η = log (exp (Mz / η)) := (Real.log_exp _).symm
      _ ≤ log S₀ := Real.log_le_log (exp_pos _) h1
  have hS0_log_pos : 0 < log S₀ := Real.log_pos (by dsimp [S₀]; exact_mod_cast (show 1 < Nat.ceil (exp (Mz / η)) + 2 by omega))
  -- Prove ∑_{x=1}^n x.factorization p = (n!).factorization p
  have hfac_sum : ∀ (m p : ℕ), ∑ x ∈ Finset.Icc 1 m, x.factorization p = (m !).factorization p := by
    intro m p
    induction m with
    | zero => simp
    | succ m ih =>
      have hsp : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
      rw [hsp, Finset.sum_insert hnot, ih, Nat.factorial_succ,
          Nat.factorization_mul (Nat.succ_ne_zero m) (Nat.factorial_ne_zero m),
          Finsupp.add_apply]
  have hlog_smooth : ∀ x : ℕ, 1 ≤ x →
      log (smoothPart z x : ℝ) = ∑ p ∈ primesLE z, (x.factorization p : ℝ) * log p := by
    intro x hx
    have hs_pos := smoothPart_pos z x
    have hprod : smoothPart z x = ∏ p ∈ primesLE z, p ^ (x.factorization p) := by
      rw [← Nat.prod_factorization_pow_eq_self hs_pos.ne']
      have hsup : (smoothPart z x).factorization.support ⊆ primesLE z := by
        intro p hp
        have hne : (smoothPart z x).factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
        rw [factorization_smoothPart] at hne
        by_cases hle : p ≤ z
        · simp only [hle, ↓reduceIte] at hne
          have hpp : p.Prime := Nat.prime_of_mem_primeFactors (by
            rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hne)
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpp⟩
        · simp [hle] at hne
      rw [Finsupp.prod_of_support_subset _ hsup _ (fun _ _ => pow_zero _)]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hpz : p ≤ z := by have := Finset.mem_range.mp (Finset.mem_filter.mp hp).1; omega
      rw [factorization_smoothPart, ite_eq_left hpz]
    rw [hprod]
    push_cast
    rw [Real.log_prod (fun p hp => pow_ne_zero _ (by exact_mod_cast (Finset.mem_filter.mp hp).2.pos.ne'))]
    simp only [Real.log_pow]
  have htotal_log : ∑ x ∈ Finset.Icc 1 n, log (smoothPart z x : ℝ) ≤ n * Mz := by
    calc ∑ x ∈ Finset.Icc 1 n, log (smoothPart z x : ℝ)
        = ∑ x ∈ Finset.Icc 1 n, ∑ p ∈ primesLE z, (x.factorization p : ℝ) * log p :=
          Finset.sum_congr rfl fun x hx => hlog_smooth x (Finset.mem_Icc.mp hx).1
      _ = ∑ p ∈ primesLE z, (∑ x ∈ Finset.Icc 1 n, (x.factorization p : ℝ)) * log p := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => (Finset.sum_mul _ _ _).symm
      _ = ∑ p ∈ primesLE z, ((n !).factorization p : ℝ) * log p := by
          refine Finset.sum_congr rfl fun p _ => ?_
          congr 1; exact_mod_cast hfac_sum n p
      _ ≤ ∑ p ∈ primesLE z, ((n : ℝ) / ((p : ℝ) - 1)) * log p := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpp : p.Prime := (Finset.mem_filter.mp hp).2
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
          have hlog_nn : 0 ≤ log p := Real.log_nonneg (by linarith)
          refine mul_le_mul_of_nonneg_right ?_ hlog_nn
          rw [le_div_iff₀ (by linarith : (0 : ℝ) < (p : ℝ) - 1)]
          have hnat := mul_padicValNat_factorial_le p n hpp
          rw [← Nat.factorization_def _ hpp] at hnat
          have hreal : (((p - 1) * (n !).factorization p : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnat
          push_cast [Nat.cast_sub hpp.one_lt.le] at hreal
          linarith
      _ = n * Mz := by
          dsimp [Mz]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => by ring
  have hmarkov : (((Finset.Icc 1 n).filter (fun x => S₀ < smoothPart z x)).card : ℝ) * log S₀ ≤
      ∑ x ∈ Finset.Icc 1 n, log (smoothPart z x : ℝ) := by
    calc (((Finset.Icc 1 n).filter (fun x => S₀ < smoothPart z x)).card : ℝ) * log S₀
        = ∑ _x ∈ (Finset.Icc 1 n).filter (fun x => S₀ < smoothPart z x), log S₀ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ (Finset.Icc 1 n).filter (fun x => S₀ < smoothPart z x), log (smoothPart z x : ℝ) := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hlt := (Finset.mem_filter.mp hx).2
          exact Real.log_le_log (by exact_mod_cast (by omega : 0 < S₀)) (by exact_mod_cast hlt.le)
      _ ≤ ∑ x ∈ Finset.Icc 1 n, log (smoothPart z x : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ => ?_
          exact Real.log_nonneg (by exact_mod_cast smoothPart_pos z x)
  have h1 : (((Finset.Icc 1 n).filter (fun x => S₀ < smoothPart z x)).card : ℝ) * log S₀ ≤
      (η * n) * log S₀ := by
    have hMz_le : Mz ≤ η * log S₀ := by
      rw [div_le_iff₀ hη] at hS0_log; linarith
    have hn_nn : (0 : ℝ) ≤ n := by positivity
    calc (((Finset.Icc 1 n).filter (fun x => S₀ < smoothPart z x)).card : ℝ) * log S₀
        ≤ n * Mz := hmarkov.trans htotal_log
      _ ≤ n * (η * log S₀) := mul_le_mul_of_nonneg_left hMz_le hn_nn
      _ = (η * n) * log S₀ := by ring
  exact le_of_mul_le_mul_right h1 hS0_log_pos

/-! ## Section 4: Single-Scale Capture Step -/

/-- Elements in `Icc 1 n` not yet active at any scale in `Ps`. -/
def badSet (n : ℕ) (Ps : List ℕ) : Finset ℕ :=
  open scoped Classical in
  (Finset.Icc 1 n).filter fun x =>
    ∀ P ∈ Ps, roughPart P x * nextPrime P ≤ n

/-- Helper: `smoothPart z x * roughPart z x = x` (for `x ≠ 0`). -/
lemma smoothPart_mul_roughPart_eq (z x : ℕ) (hx : x ≠ 0) : smoothPart z x * roughPart z x = x :=
  smoothPart_mul_roughPart z x hx

/-- `nextPrime` is monotone. -/
lemma nextPrime_mono {a b : ℕ} (hab : a ≤ b) : nextPrime a ≤ nextPrime b :=
  nextPrime_le_of_prime (nextPrime_prime b) (lt_of_le_of_lt hab (lt_nextPrime b))

/-- Helper: for `z ≤ y` and `x = s * m` with `s` `z`-smooth and `m` `z`-rough,
`smoothPart z x = s` and `roughPart z x = m`. -/
lemma smooth_rough_of_mul {z s m : ℕ} (hs : 0 < s) (hm : 0 < m)
    (hs_sm : smoothPart z s = s) (hm_rg : roughPart z m = m) :
    smoothPart z (s * m) = s ∧ roughPart z (s * m) = m := by
  have h1 : smoothPart z (s * m) = s := by
    refine Nat.eq_of_factorization_eq (smoothPart_pos z _).ne' hs.ne' fun p => ?_
    rw [factorization_smoothPart, Nat.factorization_mul hs.ne' hm.ne', Finsupp.add_apply]
    by_cases hle : p ≤ z
    · simp only [hle, ↓reduceIte]
      have hmp : m.factorization p = 0 := by
        have h1 := congrArg (fun k => k.factorization p) hm_rg
        rw [factorization_roughPart, ite_eq_right (not_lt.mpr hle)] at h1
        exact h1.symm
      omega
    · simp only [hle, ↓reduceIte]
      have h1 := congrArg (fun k => k.factorization p) hs_sm
      rw [factorization_smoothPart, ite_eq_right hle] at h1
      exact h1
  have h2 : roughPart z (s * m) = m := by
    have hmul := smoothPart_mul_roughPart z (s * m) (mul_pos hs hm).ne'
    rw [h1] at hmul
    exact Nat.eq_of_mul_eq_mul_left hs hmul
  exact ⟨h1, h2⟩

/-- For `P ≤ z` and `x = s * m` with `m` `z`-rough, `roughPart P x = roughPart P s * m`. -/
lemma roughPart_mul_of_rough_ge {P z s m : ℕ} (hPz : P ≤ z) (hs : 0 < s) (hm : 0 < m)
    (hm_rg : roughPart z m = m) :
    roughPart P (s * m) = roughPart P s * m := by
  have hr_pos : 0 < roughPart P s * m := mul_pos (roughPart_pos P s) hm
  refine Nat.eq_of_factorization_eq (roughPart_pos P _).ne' hr_pos.ne' fun p => ?_
  rw [factorization_roughPart, Nat.factorization_mul hs.ne' hm.ne',
      Nat.factorization_mul (roughPart_pos P s).ne' hm.ne',
      Finsupp.add_apply, Finsupp.add_apply, factorization_roughPart]
  by_cases hlt : P < p
  · simp [hlt]
  · simp only [hlt, ↓reduceIte]
    have hmp : m.factorization p = 0 := by
      have h1 := congrArg (fun k => k.factorization p) hm_rg
      rw [factorization_roughPart, ite_eq_right (by omega : ¬ z < p)] at h1
      exact h1.symm
    omega

/-- Helper: lower bound on `((B \ B').filter (smoothPart z · = s)).card` for a single
`z`-smooth slice `s ≤ S₀` with nonempty `goodM`. -/
private lemma slice_cap_lower {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hmertens : ∀ y : ℕ, 3 ≤ y → c₀ / log y ≤ ∏ p ∈ primesLE y, (1 - (1 : ℝ) / p))
    {Ps : List ℕ} {z y n s S₀ X_s : ℕ}
    (hz_le : ∀ P ∈ Ps, P ≤ z) (hy_gt_z : z < y) (hy3 : 3 ≤ y)
    (hy_ge_sq : (8 * S₀ * primorial z * nextPrime z) ^ 2 ≤ y)
    (hs_pos : 0 < s) (hs_le : s ≤ S₀) (hs_sm : smoothPart z s = s)
    (hX_pos : 0 < X_s) (hX_le : X_s ≤ n / s)
    (hX_cond : ∀ P ∈ Ps, roughPart P s * X_s * nextPrime P ≤ n)
    (hX_big : n ≤ 2 * nextPrime z * s * X_s) :
    let Qz := primorial z
    let Qy := primorial y
    let B := badSet n Ps
    let B' := badSet n (Ps ++ [y])
    let sliceCap := (B \ B').filter (fun x => smoothPart z x = s)
    (c₀ / 4) * (((Qz.totient : ℝ) / Qz) * X_s) - (y : ℝ) * (1 + 2 * Qy) ≤
      (sliceCap.card : ℝ) := by
  classical
  let Qz := primorial z
  let Qy := primorial y
  let Nz := nextPrime z
  have hQz_pos : 0 < Qz := primorial_pos z
  have hQy_pos : 0 < Qy := primorial_pos y
  have hNz_pos : 0 < Nz := (nextPrime_prime z).pos
  let D_s : ℕ := y / (4 * Nz * s)
  let dSet := (Finset.Icc 1 D_s).filter (fun d => Nat.Coprime d Qz)
  let wSet (d : ℕ) := (Finset.Ioc (X_s / (2 * d)) (X_s / d)).filter (fun w => Nat.Coprime w Qy)
  let pairs := dSet.sigma wSet
  let sliceCap := (badSet n Ps \ badSet n (Ps ++ [y])).filter (fun x => smoothPart z x = s)
  have hmap_sub : pairs.image (fun p => s * p.1 * p.2) ⊆ sliceCap := by
    intro x hx
    obtain ⟨⟨d, w⟩, hdw, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hd_mem, hw_mem⟩ := Finset.mem_sigma.mp hdw
    have hd_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hd_mem).1
    have hd_cop : Nat.Coprime d Qz := (Finset.mem_filter.mp hd_mem).2
    have hw_ioc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hw_mem).1
    have hw_cop : Nat.Coprime w Qy := (Finset.mem_filter.mp hw_mem).2
    have hd_pos : 0 < d := hd_icc.1
    have hd_le_Ds : d ≤ D_s := hd_icc.2
    have hw_pos : 0 < w := lt_of_le_of_lt (Nat.zero_le _) hw_ioc.1
    have hsd_mul_le : 4 * Nz * s * d ≤ y :=
      (Nat.mul_le_mul_left _ hd_le_Ds).trans (Nat.mul_div_le y (4 * Nz * s))
    have hd_le_y : d ≤ y := hd_le_Ds.trans (Nat.div_le_self _ _)
    have hd_rg : roughPart z d = d := (coprime_primorial_iff_roughPart_eq hd_pos).mp hd_cop
    have hw_rgy : roughPart y w = w := (coprime_primorial_iff_roughPart_eq hw_pos).mp hw_cop
    have hw_rgz : roughPart z w = w := by
      rw [roughPart_eq_self_iff z w hw_pos]
      intro p hp hpw
      have := (roughPart_eq_self_iff y w hw_pos).mp hw_rgy p hp hpw
      omega
    have hdw_rgz : roughPart z (d * w) = d * w := by
      rw [roughPart_eq_self_iff z (d * w) (mul_pos hd_pos hw_pos)]
      intro p hp hpdw
      rcases hp.dvd_mul.mp hpdw with h1 | h2
      · exact (roughPart_eq_self_iff z d hd_pos).mp hd_rg p hp h1
      · exact (roughPart_eq_self_iff z w hw_pos).mp hw_rgz p hp h2
    have hsd_smy : smoothPart y (s * d) = s * d := by
      rw [smoothPart_eq_self_iff y (s * d) (mul_pos hs_pos hd_pos)]
      intro p hp hpsd
      rcases hp.dvd_mul.mp hpsd with h1 | h2
      · exact ((smoothPart_eq_self_iff z s hs_pos).mp hs_sm p hp h1).trans hy_gt_z.le
      · exact (Nat.le_of_dvd hd_pos h2).trans hd_le_y
    have hdw_le_X : d * w ≤ X_s := by
      have h1 : w * d ≤ X_s := (Nat.le_div_iff_mul_le hd_pos).mp hw_ioc.2
      linarith
    have hx_le_n : s * d * w ≤ n :=
      calc s * d * w = s * (d * w) := by ring
        _ ≤ s * X_s := Nat.mul_le_mul_left s hdw_le_X
        _ ≤ s * (n / s) := Nat.mul_le_mul_left s hX_le
        _ ≤ n := Nat.mul_div_le n s
    have hx_pos : 0 < s * d * w := mul_pos (mul_pos hs_pos hd_pos) hw_pos
    have hx_smz : smoothPart z (s * d * w) = s := by
      rw [mul_assoc]
      exact (smooth_rough_of_mul hs_pos (mul_pos hd_pos hw_pos) hs_sm hdw_rgz).1
    have hx_in_B : s * d * w ∈ badSet n Ps := by
      unfold badSet
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hx_pos, hx_le_n⟩, fun P hP => ?_⟩
      rw [mul_assoc, roughPart_mul_of_rough_ge (hz_le P hP) hs_pos (mul_pos hd_pos hw_pos) hdw_rgz]
      exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hdw_le_X)) (hX_cond P hP)
    have hx_rgy : roughPart y (s * d * w) = w :=
      (smooth_rough_of_mul (mul_pos hs_pos hd_pos) hw_pos hsd_smy hw_rgy).2
    have h2dw_gt : X_s < 2 * d * w := by
      have h1 : X_s / (2 * d) + 1 ≤ w := Nat.succ_le_of_lt hw_ioc.1
      have h2 : X_s < 2 * d * (X_s / (2 * d) + 1) := Nat.lt_mul_div_succ X_s (mul_pos (by decide) hd_pos)
      exact lt_of_lt_of_le h2 (Nat.mul_le_mul_left (2 * d) h1)
    have hNy_gt_y : y < nextPrime y := lt_nextPrime y
    have hw_big : n < w * nextPrime y :=
      calc n ≤ 2 * Nz * s * X_s := hX_big
        _ < 2 * Nz * s * (2 * d * w) := Nat.mul_lt_mul_of_pos_left h2dw_gt (by positivity)
        _ = (4 * Nz * s * d) * w := by ring
        _ ≤ y * w := Nat.mul_le_mul_right w hsd_mul_le
        _ < nextPrime y * w := Nat.mul_lt_mul_of_pos_right hNy_gt_y hw_pos
        _ = w * nextPrime y := mul_comm _ _
    have hx_not_B' : s * d * w ∉ badSet n (Ps ++ [y]) := by
      intro hmem
      unfold badSet at hmem
      have hact := (Finset.mem_filter.mp hmem).2 y (List.mem_append_right _ (List.mem_singleton_self y))
      rw [hx_rgy] at hact
      omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hx_in_B, hx_not_B'⟩, hx_smz⟩
  have hmap_inj : Set.InjOn (fun p : (d : ℕ) × ℕ => s * p.1 * p.2) pairs := by
    rintro ⟨d1, w1⟩ h1 ⟨d2, w2⟩ h2 heq
    obtain ⟨hd1_mem, hw1_mem⟩ := Finset.mem_sigma.mp h1
    obtain ⟨hd2_mem, hw2_mem⟩ := Finset.mem_sigma.mp h2
    have hd1_pos : 0 < d1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd1_mem).1).1
    have hd2_pos : 0 < d2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd2_mem).1).1
    have hw1_pos : 0 < w1 := lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp (Finset.mem_filter.mp hw1_mem).1).1
    have hw2_pos : 0 < w2 := lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp (Finset.mem_filter.mp hw2_mem).1).1
    have hd1_le_y : d1 ≤ y :=
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hd1_mem).1).2.trans (Nat.div_le_self _ _)
    have hd2_le_y : d2 ≤ y :=
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hd2_mem).1).2.trans (Nat.div_le_self _ _)
    have hw1_rgy : roughPart y w1 = w1 :=
      (coprime_primorial_iff_roughPart_eq hw1_pos).mp (Finset.mem_filter.mp hw1_mem).2
    have hw2_rgy : roughPart y w2 = w2 :=
      (coprime_primorial_iff_roughPart_eq hw2_pos).mp (Finset.mem_filter.mp hw2_mem).2
    have hsd1_smy : smoothPart y (s * d1) = s * d1 := by
      rw [smoothPart_eq_self_iff y (s * d1) (mul_pos hs_pos hd1_pos)]
      intro p hp hp1
      rcases hp.dvd_mul.mp hp1 with h | h
      · exact ((smoothPart_eq_self_iff z s hs_pos).mp hs_sm p hp h).trans hy_gt_z.le
      · exact (Nat.le_of_dvd hd1_pos h).trans hd1_le_y
    have hsd2_smy : smoothPart y (s * d2) = s * d2 := by
      rw [smoothPart_eq_self_iff y (s * d2) (mul_pos hs_pos hd2_pos)]
      intro p hp hp2
      rcases hp.dvd_mul.mp hp2 with h | h
      · exact ((smoothPart_eq_self_iff z s hs_pos).mp hs_sm p hp h).trans hy_gt_z.le
      · exact (Nat.le_of_dvd hd2_pos h).trans hd2_le_y
    have hr1 := (smooth_rough_of_mul (mul_pos hs_pos hd1_pos) hw1_pos hsd1_smy hw1_rgy).2
    have hr2 := (smooth_rough_of_mul (mul_pos hs_pos hd2_pos) hw2_pos hsd2_smy hw2_rgy).2
    have hw_eq : w1 = w2 := by
      have heq' : s * d1 * w1 = s * d2 * w2 := heq
      calc w1 = roughPart y (s * d1 * w1) := hr1.symm
        _ = roughPart y (s * d2 * w2) := by rw [heq']
        _ = w2 := hr2
    subst hw_eq
    have hd_eq : d1 = d2 :=
      Nat.eq_of_mul_eq_mul_left hs_pos (Nat.eq_of_mul_eq_mul_right hw1_pos heq)
    subst hd_eq
    rfl
  have hcard_R : (∑ d ∈ dSet, ((wSet d).card : ℝ)) ≤ (sliceCap.card : ℝ) := by
    have hcard_pairs : pairs.card ≤ sliceCap.card := by
      calc pairs.card = (pairs.image (fun p => s * p.1 * p.2)).card :=
            (Finset.card_image_of_injOn hmap_inj).symm
        _ ≤ sliceCap.card := Finset.card_le_card hmap_sub
    have hsig : pairs.card = ∑ d ∈ dSet, (wSet d).card := Finset.card_sigma dSet wSet
    exact_mod_cast (hsig ▸ hcard_pairs)
  have hterm : ∀ d ∈ dSet,
      ((Qy.totient : ℝ) / Qy) * ((X_s : ℝ) / 2) * ((1 : ℝ) / d) - (1 + 2 * Qy) ≤
        ((wSet d).card : ℝ) := by
    intro d hd
    have hd_pos : 0 < d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    have hd_posR : (0 : ℝ) < d := by exact_mod_cast hd_pos
    have hab : X_s / (2 * d) ≤ X_s / d := Nat.div_le_div_left (by omega) hd_pos
    have hge := card_coprime_Ioc_ge Qy (X_s / (2 * d)) (X_s / d) hQy_pos hab
    have hlo : (X_s : ℝ) / d - 1 ≤ ((X_s / d : ℕ) : ℝ) := by
      rw [sub_le_iff_le_add, div_le_iff₀ hd_posR]
      have hlt : X_s ≤ (X_s / d + 1) * d := by
        have := Nat.div_add_mod X_s d; have := Nat.mod_lt X_s hd_pos; nlinarith
      have : (X_s : ℝ) ≤ ((X_s / d + 1) * d : ℕ) := by exact_mod_cast hlt
      push_cast at this; linarith
    have hhi : ((X_s / (2 * d) : ℕ) : ℝ) ≤ (X_s : ℝ) / (2 * d) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * d)]
      have : (X_s / (2 * d)) * (2 * d) ≤ X_s := by rw [mul_comm]; exact Nat.mul_div_le X_s (2 * d)
      have hR : ((X_s / (2 * d) * (2 * d) : ℕ) : ℝ) ≤ (X_s : ℝ) := by exact_mod_cast this
      push_cast at hR; linarith
    have hdiff : (X_s : ℝ) / 2 * ((1 : ℝ) / d) - 1 ≤
        ((X_s / d : ℕ) : ℝ) - ((X_s / (2 * d) : ℕ) : ℝ) := by
      have : (X_s : ℝ) / d - (X_s : ℝ) / (2 * d) = (X_s : ℝ) / 2 * ((1 : ℝ) / d) := by
        field_simp [hd_posR.ne']; ring
      linarith
    have hratio_le1 : (Qy.totient : ℝ) / Qy ≤ 1 := by
      rw [div_le_one (by exact_mod_cast hQy_pos)]
      exact_mod_cast Nat.totient_le Qy
    have hratio_nn : 0 ≤ (Qy.totient : ℝ) / Qy := by positivity
    nlinarith
  have hsum_le := Finset.sum_le_sum hterm
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hsum_le
  have hdSet_card_le : (dSet.card : ℝ) ≤ y := by
    have h1 : dSet.card ≤ D_s :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp [Nat.card_Icc])
    have h2 : D_s ≤ y := Nat.div_le_self _ _
    exact_mod_cast h1.trans h2
  have hcap_ge_sum :
      ((Qy.totient : ℝ) / Qy) * ((X_s : ℝ) / 2) * (∑ d ∈ dSet, (1 : ℝ) / d) -
        (y : ℝ) * (1 + 2 * Qy) ≤ (sliceCap.card : ℝ) := by
    have hcoeff_nn : 0 ≤ (1 : ℝ) + 2 * Qy := by positivity
    linarith [mul_le_mul_of_nonneg_right hdSet_card_le hcoeff_nn]
  have hlog_D : log y / 2 ≤ log ((D_s / Qz : ℕ) + 1 : ℝ) := by
    let B0 : ℝ := 8 * (S₀ : ℝ) * (Qz : ℝ) * (Nz : ℝ)
    have hS0_1 : 1 ≤ S₀ := le_trans hs_pos hs_le
    have hB0_ge1 : (1 : ℝ) ≤ B0 := by
      have hnat : 1 ≤ 8 * S₀ * Qz * Nz :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hS0_1) hQz_pos) hNz_pos
      have hR : (1 : ℝ) ≤ ((8 * S₀ * Qz * Nz : ℕ) : ℝ) := by exact_mod_cast hnat
      dsimp [B0]; push_cast at hR; linarith
    have hB0_pos : 0 < B0 := lt_of_lt_of_le zero_lt_one hB0_ge1
    have hsqR : B0 ^ 2 ≤ (y : ℝ) := by
      have hR : (((8 * S₀ * Qz * Nz) ^ 2 : ℕ) : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy_ge_sq
      dsimp [B0]; push_cast at hR; linarith
    have h4Ns_posN : 0 < 4 * Nz * s := Nat.mul_pos (Nat.mul_pos (by decide) hNz_pos) hs_pos
    have h4Ns_pos : (0 : ℝ) < 4 * (Nz : ℝ) * (s : ℝ) := by exact_mod_cast h4Ns_posN
    have h4Ns_le_halfB0 : 4 * (Nz : ℝ) * (s : ℝ) ≤ B0 / 2 := by
      have hsR : (s : ℝ) ≤ S₀ := by exact_mod_cast hs_le
      have hQz1 : (1 : ℝ) ≤ Qz := by exact_mod_cast hQz_pos
      have h1 : (s : ℝ) ≤ (S₀ : ℝ) * (Qz : ℝ) := le_trans hsR (le_mul_of_one_le_right (by positivity) hQz1)
      have h2 : 4 * (Nz : ℝ) * (s : ℝ) ≤ 4 * (Nz : ℝ) * ((S₀ : ℝ) * (Qz : ℝ)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have h3 : B0 / 2 = 4 * (Nz : ℝ) * ((S₀ : ℝ) * (Qz : ℝ)) := by dsimp [B0]; ring
      linarith
    have hy_ge_B0 : B0 ≤ (y : ℝ) :=
      le_trans (le_self_pow₀ hB0_ge1 (by decide : 2 ≠ 0)) hsqR
    have hy_div_ge2 : (2 : ℝ) ≤ (y : ℝ) / (4 * (Nz : ℝ) * (s : ℝ)) := by
      rw [le_div_iff₀ h4Ns_pos]
      linarith
    have hDs_lo : (y : ℝ) / (4 * (Nz : ℝ) * (s : ℝ)) - 1 ≤ (D_s : ℝ) := by
      rw [sub_le_iff_le_add, div_le_iff₀ h4Ns_pos]
      have hlt : y ≤ (4 * Nz * s) * (D_s + 1) := (Nat.lt_mul_div_succ y h4Ns_posN).le
      have hR : (y : ℝ) ≤ ((4 * Nz * s) * (D_s + 1) : ℕ) := by exact_mod_cast hlt
      push_cast at hR; linarith
    have hDs_ge : (y : ℝ) / (8 * (Nz : ℝ) * (s : ℝ)) ≤ (D_s : ℝ) := by
      have hhalf : (y : ℝ) / (8 * (Nz : ℝ) * (s : ℝ)) = (y : ℝ) / (4 * (Nz : ℝ) * (s : ℝ)) / 2 := by ring
      linarith
    have hQz_posR : (0 : ℝ) < Qz := by exact_mod_cast hQz_pos
    have hDs_div_ge : (D_s : ℝ) / Qz ≤ ((D_s / Qz : ℕ) : ℝ) + 1 := by
      rw [div_le_iff₀ hQz_posR]
      have hlt : D_s ≤ Qz * (D_s / Qz + 1) := (Nat.lt_mul_div_succ D_s hQz_pos).le
      have hR : (D_s : ℝ) ≤ (Qz * (D_s / Qz + 1) : ℕ) := by exact_mod_cast hlt
      push_cast at hR; linarith
    have hdenom_le : 8 * (Nz : ℝ) * (s : ℝ) * (Qz : ℝ) ≤ B0 * (Qz : ℝ) := by
      have h1 : 8 * (Nz : ℝ) * (s : ℝ) ≤ B0 := by linarith
      exact mul_le_mul_of_nonneg_right h1 hQz_posR.le
    have hB0_le_div : (y : ℝ) / B0 ≤ ((D_s / Qz : ℕ) : ℝ) + 1 := by
      have h1 : (y : ℝ) / (8 * (Nz : ℝ) * (s : ℝ) * (Qz : ℝ)) ≤ (D_s : ℝ) / Qz := by
        rw [← div_div]
        exact div_le_div_of_nonneg_right hDs_ge hQz_posR.le
      have htight : 8 * (Nz : ℝ) * (s : ℝ) * (Qz : ℝ) ≤ B0 := by
        have hsR : (s : ℝ) ≤ S₀ := by exact_mod_cast hs_le
        calc 8 * (Nz : ℝ) * (s : ℝ) * (Qz : ℝ)
            = 8 * (s : ℝ) * (Qz : ℝ) * (Nz : ℝ) := by ring
          _ ≤ 8 * (S₀ : ℝ) * (Qz : ℝ) * (Nz : ℝ) := by
              have h1 := mul_le_mul_of_nonneg_left hsR (by norm_num : (0 : ℝ) ≤ 8)
              have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ Qz)
              exact mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ Nz)
      have h3 : (y : ℝ) / B0 ≤ (y : ℝ) / (8 * (Nz : ℝ) * (s : ℝ) * (Qz : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) htight
      exact le_trans h3 (le_trans h1 hDs_div_ge)
    have hsqrt_le_B0 : Real.sqrt y ≤ (y : ℝ) / B0 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      rw [div_pow, le_div_iff₀ (pow_pos hB0_pos 2)]
      calc (y : ℝ) * B0 ^ 2 ≤ (y : ℝ) * (y : ℝ) := mul_le_mul_of_nonneg_left hsqR (by positivity)
        _ = (y : ℝ) ^ 2 := by ring
    rw [← Real.log_sqrt (by positivity : (0 : ℝ) ≤ y)]
    exact Real.log_le_log (Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < y by omega)))
      (le_trans hsqrt_le_B0 hB0_le_div)
  have hsum_inv := sum_inv_coprime_ge Qz D_s hQz_pos
  have hmert_y : c₀ / log y ≤ (Qy.totient : ℝ) / Qy := by
    rw [primorial_totient_div]; exact hmertens y hy3
  have hlogy_pos : 0 < log y := Real.log_pos (by exact_mod_cast (show 1 < y by omega))
  have hmain : (c₀ / 4) * (((Qz.totient : ℝ) / Qz) * X_s) ≤
      ((Qy.totient : ℝ) / Qy) * ((X_s : ℝ) / 2) * (∑ d ∈ dSet, (1 : ℝ) / d) := by
    have h1 : (c₀ / 4) * ((Qz.totient : ℝ) / Qz) ≤
        ((Qy.totient : ℝ) / Qy) * (1 / 2) * (∑ d ∈ dSet, (1 : ℝ) / d) := by
      have hs1 : ((Qz.totient : ℝ) / Qz) * (log y / 2) ≤ ∑ d ∈ dSet, (1 : ℝ) / d :=
        le_trans (mul_le_mul_of_nonneg_left hlog_D (by positivity)) hsum_inv
      calc (c₀ / 4) * ((Qz.totient : ℝ) / Qz)
          = (c₀ / log y) * (1 / 2) * (((Qz.totient : ℝ) / Qz) * (log y / 2)) := by
            field_simp [hlogy_pos.ne']; ring
        _ ≤ ((Qy.totient : ℝ) / Qy) * (1 / 2) * (∑ d ∈ dSet, (1 : ℝ) / d) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hmert_y (by norm_num)) hs1
              (by positivity) (by positivity)
    calc (c₀ / 4) * (((Qz.totient : ℝ) / Qz) * X_s)
        = (c₀ / 4) * ((Qz.totient : ℝ) / Qz) * X_s := by ring
      _ ≤ (((Qy.totient : ℝ) / Qy) * (1 / 2) * (∑ d ∈ dSet, (1 : ℝ) / d)) * X_s :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = ((Qy.totient : ℝ) / Qy) * ((X_s : ℝ) / 2) * (∑ d ∈ dSet, (1 : ℝ) / d) := by ring
  linarith

/-- Given a nonempty strictly increasing list `Ps` of primes `≥ 3` with last element `z`,
and any `η > 0`, there exists a prime `y > z` and a constant `C` such that for all `n`,
`#(badSet n (Ps ++ [y])) ≤ (1 - c₀ / 4) * #(badSet n Ps) + (c₀ / 4) * η * n + C`. -/
theorem single_scale_step {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hmertens : ∀ y : ℕ, 3 ≤ y → c₀ / log y ≤ ∏ p ∈ primesLE y, (1 - (1 : ℝ) / p))
    (Ps : List ℕ) (hne : Ps ≠ []) (hmono : Ps.Pairwise (· < ·))
    (hprimes : ∀ P ∈ Ps, P.Prime ∧ 3 ≤ P)
    (η : ℝ) (hη : 0 < η) :
    ∃ (y : ℕ) (C : ℝ), y.Prime ∧ (∀ P ∈ Ps, P < y) ∧ 0 ≤ C ∧
      ∀ n : ℕ,
        ((badSet n (Ps ++ [y])).card : ℝ) ≤
          (1 - c₀ / 4) * ((badSet n Ps).card : ℝ) + (c₀ / 4) * (η * n) + C := by
  let z : ℕ := Ps.getLast hne
  have hz_mem : z ∈ Ps := List.getLast_mem hne
  have hz_le : ∀ P ∈ Ps, P ≤ z := by
    intro P hP
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hP
    have hlen : Ps.length - 1 < Ps.length := by have := List.length_pos_of_ne_nil hne; omega
    have hz_eq : z = Ps[Ps.length - 1] := List.getLast_eq_getElem hne
    rw [hz_eq]
    by_cases heq : i = Ps.length - 1
    · subst heq; exact le_rfl
    · exact ((List.pairwise_iff_getElem.mp hmono) i (Ps.length - 1) hi hlen (by omega)).le
  have hz_prime : z.Prime := (hprimes z hz_mem).1
  have hz3 : 3 ≤ z := (hprimes z hz_mem).2
  let Qz : ℕ := primorial z
  have hQz_pos : 0 < Qz := primorial_pos z
  let Nz : ℕ := nextPrime z
  have hNz_pos : 0 < Nz := (nextPrime_prime z).pos
  -- Choose S₀ from Markov tail bound on smoothPart z
  obtain ⟨S₀, hS0_ge1, hS0_tail⟩ := exists_smoothPart_tail_bound z η hη
  -- Choose a prime y ≥ (8 * S₀ * Qz * Nz)^2 and y > z
  let Y_target : ℕ := max (z + 1) ((8 * S₀ * Qz * Nz) ^ 2)
  obtain ⟨y, hy_ge, hy_prime⟩ := Nat.exists_infinite_primes Y_target
  have hy_gt_z : z < y := lt_of_lt_of_le (Nat.lt_succ_self z) (le_trans (le_max_left _ _) hy_ge)
  have hy_ge_sq : (8 * S₀ * Qz * Nz) ^ 2 ≤ y := le_trans (le_max_right _ _) hy_ge
  have hy3 : 3 ≤ y := by omega
  let Qy : ℕ := primorial y
  have hQy_pos : 0 < Qy := primorial_pos y
  let C : ℝ := (S₀ : ℝ) * (c₀ / 4 * Qz + y * (1 + 2 * Qy))
  refine ⟨y, C, hy_prime, fun P hP => lt_of_le_of_lt (hz_le P hP) hy_gt_z, by positivity, ?_⟩
  intro n
  -- Split badSet n Ps into small smoothPart (≤ S₀) and large smoothPart (> S₀)
  let B := badSet n Ps
  let B' := badSet n (Ps ++ [y])
  let B_hi := B.filter (fun x => S₀ < smoothPart z x)
  let Sset := (Finset.Icc 1 S₀).filter (fun s => smoothPart z s = s)
  let sliceB (s : ℕ) := B.filter (fun x => smoothPart z x = s)
  let sliceCap (s : ℕ) := (B \ B').filter (fun x => smoothPart z x = s)
  have hslice_bound : ∀ s ∈ Sset,
      (c₀ / 4) * ((sliceB s).card : ℝ) - (c₀ / 4 * Qz + y * (1 + 2 * Qy)) ≤
        ((sliceCap s).card : ℝ) := by
    intro s hs
    have hs_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1
    have hs_pos : 0 < s := hs_icc.1
    have hs_le : s ≤ S₀ := hs_icc.2
    have hs_sm : smoothPart z s = s := (Finset.mem_filter.mp hs).2
    -- Define the exact integer upper bound X_s on m = roughPart z x
    let cond (m : ℕ) : Prop :=
      ∀ P ∈ Ps, roughPart P s * m * nextPrime P ≤ n
    have hcond_mono : ∀ m1 m2, m1 ≤ m2 → cond m2 → cond m1 := fun m1 m2 hle h P hP =>
      le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hle)) (h P hP)
    -- Largest m ≤ n / s satisfying cond m
    let goodM := (Finset.Icc 1 (n / s)).filter (fun m => ∀ P ∈ Ps, roughPart P s * m * nextPrime P ≤ n)
    let X_s : ℕ := goodM.sup id
    have hX_le : X_s ≤ n / s := by
      refine Finset.sup_le fun m hm => (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
    -- Check sliceB s maps injectively into (Icc 1 X_s).filter (Coprime · Qz)
    have hB_card_le : (sliceB s).card ≤ ((Finset.Icc 1 X_s).filter (fun m => Nat.Coprime m Qz)).card := by
      refine Finset.card_le_card_of_injOn (roughPart z) ?_ ?_
      · intro x hx
        have hxf := Finset.mem_filter.mp hx
        have hxB := Finset.mem_filter.mp hxf.1
        have hx_sm : smoothPart z x = s := hxf.2
        have hx_icc := Finset.mem_Icc.mp hxB.1
        have hm_pos : 0 < roughPart z x := roughPart_pos z x
        have hmul : s * roughPart z x = x := by
          rw [← hx_sm]; exact smoothPart_mul_roughPart z x (by omega)
        have hm_le : roughPart z x ≤ n / s :=
          (Nat.le_div_iff_mul_le hs_pos).mpr (by rw [mul_comm, hmul]; exact hx_icc.2)
        have hm_rg : roughPart z (roughPart z x) = roughPart z x := roughPart_idem z x
        have hm_good : roughPart z x ∈ goodM := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩, fun P hP => ?_⟩
          have hrP := roughPart_mul_of_rough_ge (hz_le P hP) hs_pos hm_pos hm_rg
          rw [← hrP, hmul]
          exact hxB.2 P hP
        have hm_le_X : roughPart z x ≤ X_s := Finset.le_sup (f := id) hm_good
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_pos, hm_le_X⟩,
          (coprime_primorial_iff_roughPart_eq hm_pos).mpr hm_rg⟩
      · intro x1 hx1 x2 hx2 heq
        have hs1 : smoothPart z x1 = s := (Finset.mem_filter.mp hx1).2
        have hs2 : smoothPart z x2 = s := (Finset.mem_filter.mp hx2).2
        have hx1_pos : 0 < x1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx1).1).1).1
        have hx2_pos : 0 < x2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx2).1).1).1
        rw [← smoothPart_mul_roughPart z x1 hx1_pos.ne', ← smoothPart_mul_roughPart z x2 hx2_pos.ne', hs1, hs2, heq]
    -- Also note: if X_s = 0, then sliceB s = ∅, inequality holds trivially!
    by_cases hX0 : X_s = 0
    · have : (sliceB s).card = 0 := by
        rw [hX0] at hB_card_le; simpa using hB_card_le
      rw [this]; simp only [Nat.cast_zero, mul_zero, zero_sub]
      have herr_nn : 0 ≤ c₀ / 4 * Qz + y * (1 + 2 * Qy) := by positivity
      have hcap_nn : (0 : ℝ) ≤ (sliceCap s).card := by positivity
      linarith
    -- Otherwise X_s ≥ 1 and X_s ∈ goodM!
    have hX_pos : 0 < X_s := Nat.pos_of_ne_zero hX0
    have hX_mem : X_s ∈ goodM := by
      have hne_g : goodM.Nonempty := by
        by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
        exact hX0 (by dsimp [X_s]; rw [he]; simp)
      obtain ⟨m, hm, hmeq⟩ := Finset.exists_mem_eq_sup goodM hne_g id
      have hxm : X_s = m := by simpa [X_s] using hmeq
      exact hxm ▸ hm
    have hX_cond : ∀ P ∈ Ps, roughPart P s * X_s * nextPrime P ≤ n :=
      (Finset.mem_filter.mp hX_mem).2
    have hX_big : n ≤ 2 * Nz * s * X_s := by
      by_cases hdiv : X_s = n / s
      · have hlt : n < s * (X_s + 1) := by
          rw [hdiv]
          have hdm := Nat.div_add_mod n s
          have hmod := Nat.mod_lt n hs_pos
          nlinarith
        have h1 : s * (X_s + 1) ≤ 2 * s * X_s := by nlinarith
        have hNz1 : 1 ≤ Nz := hNz_pos
        nlinarith
      · have hlt_div : X_s + 1 ≤ n / s := Nat.succ_le_of_lt (lt_of_le_of_ne hX_le hdiv)
        have hnot_good : X_s + 1 ∉ goodM := fun hm => by
          have hle := Finset.le_sup (f := id) hm
          change X_s + 1 ≤ X_s at hle; omega
        have hfail : ¬ ∀ P ∈ Ps, roughPart P s * (X_s + 1) * nextPrime P ≤ n := fun h =>
          hnot_good (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hlt_div⟩, h⟩)
        push Not at hfail
        obtain ⟨P, hP, hgt⟩ := hfail
        have hrl : roughPart P s ≤ s := roughPart_le P s hs_pos.ne'
        have hNP : nextPrime P ≤ Nz := nextPrime_mono (hz_le P hP)
        have hmul_le : roughPart P s * (X_s + 1) * nextPrime P ≤ Nz * s * (2 * X_s) := by
          calc roughPart P s * (X_s + 1) * nextPrime P
              ≤ s * (2 * X_s) * Nz := by
                refine Nat.mul_le_mul (Nat.mul_le_mul hrl (by omega)) hNP
            _ = Nz * s * (2 * X_s) := by ring
        nlinarith
    have hcap_ge := slice_cap_lower hc₀ hmertens hz_le hy_gt_z hy3 hy_ge_sq hs_pos hs_le hs_sm
      hX_pos hX_le hX_cond hX_big
    have hB_upper : ((sliceB s).card : ℝ) ≤ ((Qz.totient : ℝ) / Qz) * X_s + Qz :=
      le_trans (by exact_mod_cast hB_card_le) (card_coprime_Icc_le Qz X_s hQz_pos)
    have hmul := mul_le_mul_of_nonneg_left hB_upper (by positivity : (0 : ℝ) ≤ c₀ / 4)
    linarith
  -- Sum hslice_bound over s ∈ Sset
  have hsum_slice := Finset.sum_le_sum hslice_bound
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hsum_slice
  have hSset_card_le : (Sset.card : ℝ) ≤ S₀ := by
    have : Sset.card ≤ S₀ := (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp [Nat.card_Icc])
    exact_mod_cast this
  have hsum_B : ((B.card : ℝ) - η * n) ≤ ∑ s ∈ Sset, ((sliceB s).card : ℝ) := by
    have hdisj_B : Set.PairwiseDisjoint (Sset : Set ℕ) sliceB := by
      intro s1 _ s2 _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]; intro x h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hpart : B \ B_hi ⊆ Sset.biUnion sliceB := by
      intro x hx
      obtain ⟨hxB, hxnh⟩ := Finset.mem_sdiff.mp hx
      have hsm_le : smoothPart z x ≤ S₀ := by
        by_contra hgt; push Not at hgt
        exact hxnh (Finset.mem_filter.mpr ⟨hxB, hgt⟩)
      have hsm_pos : 1 ≤ smoothPart z x := smoothPart_pos z x
      have hsm_id : smoothPart z (smoothPart z x) = smoothPart z x := by
        refine Nat.eq_of_factorization_eq (smoothPart_pos z _).ne' (smoothPart_pos z _).ne' fun p => ?_
        rw [factorization_smoothPart, factorization_smoothPart]
        by_cases hle : p ≤ z <;> simp [hle]
      exact Finset.mem_biUnion.mpr ⟨smoothPart z x,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hsm_pos, hsm_le⟩, hsm_id⟩,
        Finset.mem_filter.mpr ⟨hxB, rfl⟩⟩
    have hcard_ge : (B \ B_hi).card ≤ ∑ s ∈ Sset, (sliceB s).card := by
      rw [← Finset.card_biUnion hdisj_B]
      exact Finset.card_le_card hpart
    have hhi_le : (B_hi.card : ℝ) ≤ η * n := by
      have hsub : B_hi ⊆ (Finset.Icc 1 n).filter (fun x => S₀ < smoothPart z x) :=
        Finset.filter_subset_filter _ (Finset.filter_subset _ _)
      exact le_trans (by exact_mod_cast Finset.card_le_card hsub) (hS0_tail n)
    have hsdiff : B.card - B_hi.card = (B \ B_hi).card :=
      (Finset.card_sdiff_of_subset (Finset.filter_subset _ _)).symm
    have hBhi_le_B : B_hi.card ≤ B.card := Finset.card_le_card (Finset.filter_subset _ _)
    have hR : ((B.card : ℝ) - B_hi.card) ≤ ∑ s ∈ Sset, ((sliceB s).card : ℝ) := by
      have h1 : ((B.card - B_hi.card : ℕ) : ℝ) = (B.card : ℝ) - B_hi.card :=
        Nat.cast_sub hBhi_le_B
      rw [← h1, hsdiff]
      exact_mod_cast hcard_ge
    linarith
  have hsum_cap : ∑ s ∈ Sset, ((sliceCap s).card : ℝ) ≤ (B.card : ℝ) - (B'.card : ℝ) := by
    have hdisj_C : Set.PairwiseDisjoint (Sset : Set ℕ) sliceCap := by
      intro s1 _ s2 _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]; intro x h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hsub : Sset.biUnion sliceCap ⊆ B \ B' := by
      intro x hx
      obtain ⟨s, _, hxs⟩ := Finset.mem_biUnion.mp hx
      exact (Finset.mem_filter.mp hxs).1
    have hcard_le : ∑ s ∈ Sset, (sliceCap s).card ≤ (B \ B').card := by
      rw [← Finset.card_biUnion hdisj_C]
      exact Finset.card_le_card hsub
    have hB'_sub_B : B' ⊆ B := by
      intro x hx
      have hxf := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hxf.1, fun P hP => hxf.2 P (List.mem_append_left _ hP)⟩
    have hR : ((B \ B').card : ℝ) = (B.card : ℝ) - (B'.card : ℝ) := by
      rw [Finset.card_sdiff_of_subset hB'_sub_B, Nat.cast_sub (Finset.card_le_card hB'_sub_B)]
    rw [← hR]
    exact_mod_cast hcard_le
  have herr_nn : 0 ≤ c₀ / 4 * Qz + y * (1 + 2 * Qy) := by positivity
  have hC_ge : (Sset.card : ℝ) * (c₀ / 4 * Qz + y * (1 + 2 * Qy)) ≤ C :=
    mul_le_mul_of_nonneg_right hSset_card_le herr_nn
  have hB_mul := mul_le_mul_of_nonneg_left hsum_B (by positivity : (0 : ℝ) ≤ c₀ / 4)
  linarith

/-! ## Section 5: Multi-Scale Induction and Main Density Theorem -/

/-- Unconditional multi-scale density covering lemma:
For any `δ > 0` and `K_min ≥ 2`, there exist strictly increasing primes `Ps` (all `≥ 3`),
a weight bound `W_max`, and `N₀` such that for all `n ≥ N₀`, the kept fibers
`multiScaleFibers n Ps K_min` cover all but at most `δ * n` elements of `{1, ..., n}`. -/
theorem exists_multiscale_cover (δ : ℝ) (hδ : 0 < δ) (K_min : ℕ) (hK : 2 ≤ K_min) :
    ∃ (Ps : List ℕ) (W_max N₀ : ℕ),
      Ps.Pairwise (· < ·) ∧
      (∀ P ∈ Ps, P.Prime ∧ 2 ≤ P) ∧
      (∀ P ∈ Ps, nextPrime P ≤ W_max) ∧
      ∀ n ≥ N₀,
        let covered := (multiScaleFibers n Ps K_min (by omega)).foldr (fun f s => f.elems ∪ s) ∅
        (((Finset.Icc 1 n) \ covered).card : ℝ) ≤ δ * (n : ℝ) := by
  obtain ⟨c₀, hc₀_pos, hmertens⟩ := prod_one_sub_inv_prime_ge
  -- Show c₀ / 4 < 1 using hmertens at y = 3
  have hc1_lt1 : c₀ / 4 < 1 := by
    have h3 : c₀ / log (3 : ℝ) ≤ 1 / 3 := by
      have h := hmertens 3 le_rfl
      have hprod3 : ∏ p ∈ primesLE 3, (1 - (1 : ℝ) / p) = 1 / 3 := by
        have : primesLE 3 = {2, 3} := by decide
        rw [this]; norm_num
      rw [hprod3] at h
      simpa using h
    have hlog3_pos : 0 < log (3 : ℝ) := Real.log_pos (by norm_num)
    have hlog3_le : log (3 : ℝ) ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
      linarith
    rw [div_le_iff₀ hlog3_pos] at h3
    linarith
  have hc1_pos : 0 < c₀ / 4 := by positivity
  -- Choose P₁ so that ∏_{p ≤ P₁} (1 - 1/p) < δ / (8 * K_min)
  have hK_posR : (0 : ℝ) < K_min := by exact_mod_cast (by omega : 0 < K_min)
  obtain ⟨P₁, hP1_prime, hP1_ge3, hP1_prod⟩ :=
    exists_prime_prod_lt (show 0 < δ / (8 * (K_min : ℝ)) by positivity)
  -- Choose M so that (1 - c₀/4)^M ≤ δ/4
  have hr_nn : 0 ≤ 1 - c₀ / 4 := by linarith
  have hr_lt1 : 1 - c₀ / 4 < 1 := by linarith
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (show 0 < δ / 4 by positivity) hr_lt1
  -- Inductively append M primes starting from [P₁]
  have hbuild : ∀ k : ℕ, ∃ (Ps : List ℕ) (C : ℝ),
      Ps ≠ [] ∧ Ps.Pairwise (· < ·) ∧ (∀ P ∈ Ps, P.Prime ∧ 3 ≤ P) ∧ P₁ ∈ Ps ∧
      (∀ P ∈ Ps, P₁ ≤ P) ∧ 0 ≤ C ∧
      ∀ n : ℕ, ((badSet n Ps).card : ℝ) ≤
        (1 - c₀ / 4) ^ k * n + (δ / 4) * n + C := by
    intro k
    induction k with
    | zero =>
      refine ⟨[P₁], 0, by simp, by simp, by intro P hP; simp at hP; subst hP; exact ⟨hP1_prime, hP1_ge3⟩,
        by simp, by intro P hP; simp at hP; subst hP; exact le_rfl, le_rfl, fun n => ?_⟩
      have hle : (badSet n [P₁]).card ≤ n :=
        (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
      have hleR : ((badSet n [P₁]).card : ℝ) ≤ n := by exact_mod_cast hle
      simp only [pow_zero, one_mul, add_zero]
      have : 0 ≤ (δ / 4) * n := by positivity
      linarith
    | succ k ih =>
      obtain ⟨Ps, C, hne, hmono, hpr, hP1_mem, hP1_le, hC_nn, hbound⟩ := ih
      obtain ⟨y, C_step, hy_prime, hlt_y, hCs_nn, hstep⟩ :=
        single_scale_step hc₀_pos hmertens Ps hne hmono hpr (δ / 4) (by positivity)
      refine ⟨Ps ++ [y], C + C_step, by simp, ?_, ?_, List.mem_append_left _ hP1_mem, ?_,
        by linarith, fun n => ?_⟩
      · exact List.pairwise_append.mpr ⟨hmono, by simp, fun P hP q hq => by
          simp at hq; subst hq; exact hlt_y P hP⟩
      · intro P hP
        rcases List.mem_append.mp hP with h1 | h2
        · exact hpr P h1
        · simp at h2; subst h2; exact ⟨hy_prime, by
            have := (hpr P₁ hP1_mem).2; have := hlt_y P₁ hP1_mem; omega⟩
      · intro P hP
        rcases List.mem_append.mp hP with h1 | h2
        · exact hP1_le P h1
        · simp at h2; subst h2; exact (hlt_y P₁ hP1_mem).le
      · have hs := hstep n
        have hb := hbound n
        have hcalc : (1 - c₀ / 4) * ((1 - c₀ / 4) ^ k * n + δ / 4 * n + C) +
            c₀ / 4 * (δ / 4 * n) + C_step ≤
            (1 - c₀ / 4) ^ (k + 1) * n + δ / 4 * n + (C + C_step) := by
          have : (1 - c₀ / 4) * C ≤ C := by nlinarith
          have : (1 - c₀ / 4) * (δ / 4 * n) + c₀ / 4 * (δ / 4 * n) = δ / 4 * n := by ring
          rw [pow_succ']
          linarith
        nlinarith
  obtain ⟨Ps, C_bad, hne, hmono, hpr, hP1_mem, hP1_le, hC_nn, hbad_bound⟩ := hbuild M
  let W_max : ℕ := Ps.foldr (fun P m => max (nextPrime P) m) 0
  have hW_le : ∀ P ∈ Ps, nextPrime P ≤ W_max := by
    intro P hP
    have haux : ∀ L : List ℕ, P ∈ L → nextPrime P ≤ L.foldr (fun Q m => max (nextPrime Q) m) 0 := by
      intro L hL
      induction L with
      | nil => cases hL
      | cons a as ih =>
        simp only [List.foldr_cons]
        rcases List.mem_cons.mp hL with rfl | h
        · exact le_max_left _ _
        · exact le_trans (ih h) (le_max_right _ _)
    exact haux Ps hP
  let Q1 : ℕ := primorial P₁
  let N₀ : ℕ := max W_max (Nat.ceil (4 * (C_bad + (K_min : ℝ) * Q1) / δ) + 1)
  refine ⟨Ps, W_max, N₀, hmono, fun P hP => ⟨(hpr P hP).1, by have := (hpr P hP).2; omega⟩, hW_le, ?_⟩
  intro n hn
  have hn_ge_W : W_max ≤ n := le_trans (le_max_left _ _) hn
  have hn_err : C_bad + (K_min : ℝ) * Q1 ≤ (δ / 4) * n := by
    have h1 : 4 * (C_bad + (K_min : ℝ) * Q1) / δ ≤ (n : ℝ) := by
      have hc := Nat.le_ceil (4 * (C_bad + (K_min : ℝ) * Q1) / δ)
      have h2 : Nat.ceil (4 * (C_bad + (K_min : ℝ) * Q1) / δ) ≤ n := by
        have := le_trans (le_max_right _ _) hn; omega
      have h2R : (Nat.ceil (4 * (C_bad + (K_min : ℝ) * Q1) / δ) : ℝ) ≤ n := by exact_mod_cast h2
      linarith
    rw [div_le_iff₀ hδ] at h1
    linarith
  let covered := (multiScaleFibers n Ps K_min (by omega)).foldr (fun f s => f.elems ∪ s) ∅
  have hmem_cov : ∀ x : ℕ, x ∈ covered ↔
      ∃ f ∈ multiScaleFibers n Ps K_min (by omega), x ∈ f.elems := by
    intro x
    have haux : ∀ L : List (Fiber n),
        x ∈ L.foldr (fun f s => f.elems ∪ s) ∅ ↔ ∃ f ∈ L, x ∈ f.elems := by
      intro L; induction L with
      | nil => simp
      | cons a as ih => simp [List.foldr_cons, Finset.mem_union, ih]
    exact haux _
  -- Every x ∈ Icc 1 n \ covered belongs to either badSet n Ps or {x : roughPart P₁ x * K_min > n}
  let smallFib := (Finset.Icc 1 n).filter (fun x => n < roughPart P₁ x * K_min)
  have huncov_sub : (Finset.Icc 1 n) \ covered ⊆ badSet n Ps ∪ smallFib := by
    intro x hx
    obtain ⟨hx_icc, hx_ncov⟩ := Finset.mem_sdiff.mp hx
    by_cases hbad : ∀ P ∈ Ps, roughPart P x * nextPrime P ≤ n
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx_icc, hbad⟩)
    · push Not at hbad
      -- Take the largest active index j < Ps.length
      let actIdx := (Finset.range Ps.length).filter (fun j =>
        if hj : j < Ps.length then n < roughPart Ps[j] x * nextPrime Ps[j] else False)
      have hact_ne : actIdx.Nonempty := by
        obtain ⟨P, hP, hgt⟩ := hbad
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hP
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, by simp [hj, hgt]⟩⟩
      let j := actIdx.max' hact_ne
      have hj_mem : j ∈ actIdx := Finset.max'_mem actIdx hact_ne
      have hj_lt : j < Ps.length := Finset.mem_range.mp (Finset.mem_filter.mp hj_mem).1
      have hj_act : n < roughPart Ps[j] x * nextPrime Ps[j] := by
        have := (Finset.mem_filter.mp hj_mem).2
        simpa [hj_lt] using this
      let u := roughPart Ps[j] x
      have hu_ge2 : 2 ≤ u := by
        by_contra hlt; push Not at hlt
        have hu1 : u = 1 := by have := roughPart_pos Ps[j] x; omega
        have hNW : nextPrime Ps[j] ≤ W_max := hW_le Ps[j] (List.getElem_mem hj_lt)
        change n < u * nextPrime Ps[j] at hj_act
        rw [hu1, one_mul] at hj_act
        omega
      by_cases huK : u * K_min ≤ n
      · -- Then (j, u) satisfies isKeptRoot and x ∈ mkKeptFiber (j, u), contradiction!
        have hu_rg : roughPart Ps[j] u = u := roughPart_idem Ps[j] x
        have htop : ∀ ℓ, j < ℓ → ∀ (hℓ : ℓ < Ps.length),
            roughPart Ps[ℓ] u * nextPrime Ps[ℓ] ≤ n := by
          intro ℓ hjl hℓ
          have hle_P : Ps[j] ≤ Ps[ℓ] :=
            ((List.pairwise_iff_getElem.mp hmono) j ℓ hj_lt hℓ hjl).le
          have hr_eq : roughPart Ps[ℓ] u = roughPart Ps[ℓ] x := by
            refine Nat.eq_of_factorization_eq (roughPart_pos _ _).ne' (roughPart_pos _ _).ne' fun p => ?_
            rw [factorization_roughPart, factorization_roughPart, factorization_roughPart]
            by_cases h1 : Ps[ℓ] < p
            · simp [h1, show Ps[j] < p by omega]
            · simp [h1]
          rw [hr_eq]
          by_contra hgt; push Not at hgt
          have hmem_l : ℓ ∈ actIdx :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hℓ, by simp [hℓ, hgt]⟩
          have := Finset.le_max' actIdx ℓ hmem_l
          omega
        have hkept : isKeptRoot n Ps K_min (j, u) := ⟨hj_lt, hu_ge2, huK, hu_rg, hj_act, htop⟩
        have hx_in : x ∈ (mkKeptFiber n Ps K_min (by omega) (j, u) hkept).elems := by
          show x ∈ (Finset.Icc 1 (n / u)).image (u * ·)
          have hd_pos : 0 < smoothPart Ps[j] x := smoothPart_pos Ps[j] x
          have hmul : u * smoothPart Ps[j] x = x := by
            rw [mul_comm]; exact smoothPart_mul_roughPart Ps[j] x (by have := (Finset.mem_Icc.mp hx_icc).1; omega)
          have hd_le : smoothPart Ps[j] x ≤ n / u :=
            (Nat.le_div_iff_mul_le (by omega : 0 < u)).mpr
              (by rw [mul_comm, hmul]; exact (Finset.mem_Icc.mp hx_icc).2)
          exact Finset.mem_image.mpr ⟨smoothPart Ps[j] x, Finset.mem_Icc.mpr ⟨hd_pos, hd_le⟩, hmul⟩
        exact absurd ((hmem_cov x).mpr
          ⟨mkKeptFiber n Ps K_min (by omega) (j, u) hkept,
            (mem_multiScaleFibers_iff (by omega)).mpr ⟨(j, u), hkept, rfl⟩, hx_in⟩) hx_ncov
      · -- Otherwise n < u * K_min, and since P₁ ≤ Ps[j], u ∣ roughPart P₁ x so n < roughPart P₁ x * K_min!
        push Not at huK
        have hP1_le_Pj : P₁ ≤ Ps[j] := hP1_le Ps[j] (List.getElem_mem hj_lt)
        have hu_le_u1 : u ≤ roughPart P₁ x := by
          refine Nat.le_of_dvd (roughPart_pos P₁ x) ?_
          rw [← Nat.factorization_le_iff_dvd (roughPart_pos Ps[j] x).ne' (roughPart_pos P₁ x).ne']
          intro p
          rw [factorization_roughPart, factorization_roughPart]
          by_cases h1 : Ps[j] < p
          · simp [h1, show P₁ < p by omega]
          · simp [h1]
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx_icc, lt_of_lt_of_le huK (Nat.mul_le_mul_right _ hu_le_u1)⟩)
  -- Bound smallFib.card ≤ K_min * ((Q1.totient / Q1) * n + Q1) ≤ (δ / 8) * n + K_min * Q1
  have hsmall_le : (smallFib.card : ℝ) ≤ (δ / 8) * n + (K_min : ℝ) * Q1 := by
    have hsub : smallFib ⊆ (Finset.Icc 1 K_min).biUnion fun d =>
        ((Finset.Icc 1 (n / d)).filter (fun u => Nat.Coprime u Q1)).image (d * ·) := by
      intro x hx
      obtain ⟨hx_icc, hx_big⟩ := Finset.mem_filter.mp hx
      have hd_pos : 0 < smoothPart P₁ x := smoothPart_pos P₁ x
      have hu_pos : 0 < roughPart P₁ x := roughPart_pos P₁ x
      have hmul : smoothPart P₁ x * roughPart P₁ x = x :=
        smoothPart_mul_roughPart P₁ x (by have := (Finset.mem_Icc.mp hx_icc).1; omega)
      have hd_le_K : smoothPart P₁ x ≤ K_min := by
        have hxn : x ≤ n := (Finset.mem_Icc.mp hx_icc).2
        nlinarith
      have hu_le : roughPart P₁ x ≤ n / smoothPart P₁ x :=
        (Nat.le_div_iff_mul_le hd_pos).mpr (by rw [mul_comm, hmul]; exact (Finset.mem_Icc.mp hx_icc).2)
      have hu_rg : roughPart P₁ (roughPart P₁ x) = roughPart P₁ x := roughPart_idem P₁ x
      refine Finset.mem_biUnion.mpr ⟨smoothPart P₁ x, Finset.mem_Icc.mpr ⟨hd_pos, hd_le_K⟩, ?_⟩
      exact Finset.mem_image.mpr ⟨roughPart P₁ x,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hu_pos, hu_le⟩,
          (coprime_primorial_iff_roughPart_eq hu_pos).mpr hu_rg⟩, hmul⟩
    have hcard_le : (smallFib.card : ℝ) ≤
        ∑ d ∈ Finset.Icc 1 K_min, (((Finset.Icc 1 (n / d)).filter (fun u => Nat.Coprime u Q1)).card : ℝ) := by
      have h1 : smallFib.card ≤ ∑ d ∈ Finset.Icc 1 K_min,
          (((Finset.Icc 1 (n / d)).filter (fun u => Nat.Coprime u Q1)).image (d * ·)).card :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      have h2 : ∀ d ∈ Finset.Icc 1 K_min,
          (((Finset.Icc 1 (n / d)).filter (fun u => Nat.Coprime u Q1)).image (d * ·)).card ≤
            ((Finset.Icc 1 (n / d)).filter (fun u => Nat.Coprime u Q1)).card :=
        fun _ _ => Finset.card_image_le
      exact_mod_cast h1.trans (Finset.sum_le_sum h2)
    have hQ1_pos : 0 < Q1 := primorial_pos P₁
    have hterm : ∀ d ∈ Finset.Icc 1 K_min,
        (((Finset.Icc 1 (n / d)).filter (fun u => Nat.Coprime u Q1)).card : ℝ) ≤
          (δ / (8 * K_min)) * n + Q1 := by
      intro d hd
      have h1 := card_coprime_Icc_le Q1 (n / d) hQ1_pos
      have h2 : ((n / d : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.div_le_self n d
      have h3 : (Q1.totient : ℝ) / Q1 ≤ δ / (8 * K_min) := by
        rw [primorial_totient_div]; exact hP1_prod.le
      have hQ1_nn : 0 ≤ (Q1.totient : ℝ) / Q1 := by positivity
      nlinarith
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at hsum
    have hK_eq : (K_min + 1 - 1 : ℕ) = K_min := by omega
    rw [hK_eq] at hsum
    have hprod_eq : (K_min : ℝ) * ((δ / (8 * K_min)) * n + Q1) = (δ / 8) * n + (K_min : ℝ) * Q1 := by
      field_simp [hK_posR.ne']
    linarith
  -- Combine all bounds!
  have hcard_union : (((Finset.Icc 1 n) \ covered).card : ℝ) ≤
      ((badSet n Ps).card : ℝ) + (smallFib.card : ℝ) := by
    have h1 := (Finset.card_le_card huncov_sub).trans (Finset.card_union_le _ _)
    exact_mod_cast h1
  have hbad := hbad_bound n
  have hpow_le : (1 - c₀ / 4) ^ M * n ≤ (δ / 4) * n :=
    mul_le_mul_of_nonneg_right hM.le (by positivity)
  linarith

end

end Erdos872
