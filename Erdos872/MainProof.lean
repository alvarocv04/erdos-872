import Erdos872.Statement
import Erdos872.GameEngine
import Erdos872.RoughFibers
import Erdos872.DensityLemma

/-!
# Main Proof: Disproof of Erdős Problem #872, Part (i)

This module assembles the unconditional multi-scale density covering lemma
(`Erdos872.exists_multiscale_cover`), the rough-fiber hierarchy (`scaleFiber`), and the
memoryless priority strategy (`Erdos872.phase_majorization`) to prove unconditionally:

- `erdos_872_o_n : ∀ ε > (0 : ℝ), ∀ᶠ n in Filter.atTop, (Erdos872.L n : ℝ) < ε * n`
- `erdos_872_parts_i_disproof : ¬ (∃ ε > (0 : ℝ), ∀ᶠ n in Filter.atTop, (Erdos872.L n : ℝ) ≥ ε * n)`

**Zero `sorry`, zero custom axioms, zero `native_decide`.**
-/

namespace Erdos872

noncomputable section

open Nat Real Finset BigOperators Filter

/-! ## Section 1: Fiber Hierarchy Parameters and Invariants -/

/-- Specification of one depth level of the multi-scale fiber hierarchy. -/
structure ScaleSpec where
  K : ℕ
  Ps : List ℕ
  W : ℕ
  N0 : ℕ
  hK : 3 ≤ K
  hmono : Ps.Pairwise (· < ·)
  hP2 : ∀ P ∈ Ps, P.Prime ∧ 2 ≤ P
  hW : ∀ P ∈ Ps, nextPrime P ≤ W

/-- Density covering property bundled with a `ScaleSpec`. -/
def ScaleSpec.covers (s : ScaleSpec) (δ : ℝ) : Prop :=
  ∀ n ≥ s.N0,
    let covered := (multiScaleFibers n s.Ps s.K (by have := s.hK; omega)).foldr
      (fun f acc => f.elems ∪ acc) ∅
    (((Finset.Icc 1 n) \ covered).card : ℝ) ≤ δ * (n : ℝ)

/-- Bottom-up construction of a `T`-depth sequence of `ScaleSpec`s satisfying:
- Each `s_d` covers all but `δ * n` of `{1, ..., n}` for `n ≥ s_d.N0`.
- For every `d`, `s_d.K ≥ max 3 (⌈8 * T / ε⌉ + 1)`.
- For every `d < T - 1`, `s_d.K ≥ s_{d+1}.N0`.
- For every `d₁ < d₂`, `s_{d₁}.K ≥ ⌈8 * T^2 * s_{d₂}.W / ε⌉ + 1`. -/
private lemma build_specs (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (T : ℕ) (hT : 1 ≤ T) :
    ∀ k : ℕ, ∃ specs : List ScaleSpec,
      specs.length = k ∧
      (∀ s ∈ specs, s.covers δ) ∧
      (∀ s ∈ specs, 8 * (T : ℝ) ≤ ε * (s.K : ℝ)) ∧
      (∀ i (hi : i + 1 < specs.length), specs[i + 1].N0 ≤ specs[i].K) ∧
      (∀ i j (hi : i < specs.length) (hj : j < specs.length), i < j →
        8 * (T : ℝ) ^ 2 * (specs[j].W : ℝ) ≤ ε * (specs[i].K : ℝ)) := by
  intro k
  induction k with
  | zero =>
    exact ⟨[], rfl, by simp, by simp, by intro i hi; simp at hi, by intro i j hi; simp at hi⟩
  | succ k ih =>
    obtain ⟨tail, hlen, hcov, hK_T, hN_next, hK_W⟩ := ih
    let N_next : ℕ := match tail with
      | [] => 0
      | s :: _ => s.N0
    let W_after : ℕ := tail.foldr (fun s m => max s.W m) 1
    have hW_after_ge : ∀ s ∈ tail, s.W ≤ W_after := by
      intro s hs
      have haux : ∀ L : List ScaleSpec, s ∈ L → s.W ≤ L.foldr (fun t m => max t.W m) 1 := by
        intro L hL
        induction L with
        | nil => cases hL
        | cons a as ihL =>
          simp only [List.foldr_cons]
          rcases List.mem_cons.mp hL with rfl | h
          · exact le_max_left _ _
          · exact (ihL h).trans (le_max_right _ _)
      exact haux tail hs
    let K : ℕ := max (max 3 (Nat.ceil (8 * (T : ℝ) / ε) + 1))
      (max N_next (Nat.ceil (8 * (T : ℝ) ^ 2 * (W_after : ℝ) / ε) + 1))
    have hK3 : 3 ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
    obtain ⟨Ps, W, N0, hmono, hP2, hW, hcovers⟩ :=
      exists_multiscale_cover δ hδ K (by omega)
    let head : ScaleSpec := ⟨K, Ps, W, N0, hK3, hmono, hP2, hW⟩
    have hhead_cov : head.covers δ := hcovers
    have hhead_KT : 8 * (T : ℝ) ≤ ε * (head.K : ℝ) := by
      have h1 : Nat.ceil (8 * (T : ℝ) / ε) ≤ K :=
        le_trans (by omega : Nat.ceil (8 * (T : ℝ) / ε) ≤ Nat.ceil (8 * (T : ℝ) / ε) + 1)
          (le_trans (le_max_right _ _) (le_max_left _ _))
      have h2 : 8 * (T : ℝ) / ε ≤ (K : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
      rw [div_le_iff₀ hε] at h2
      linarith
    have hhead_N : ∀ (h : 0 < tail.length), tail[0].N0 ≤ head.K := by
      intro hpos
      cases tail with
      | nil => simp at hpos
      | cons s ss =>
        show s.N0 ≤ K
        exact le_trans (le_max_left _ _) (le_max_right _ _)
    have hhead_W : ∀ s ∈ tail, 8 * (T : ℝ) ^ 2 * (s.W : ℝ) ≤ ε * (head.K : ℝ) := by
      intro s hs
      have h1 : Nat.ceil (8 * (T : ℝ) ^ 2 * (W_after : ℝ) / ε) ≤ K :=
        le_trans (by omega : Nat.ceil (8 * (T : ℝ) ^ 2 * (W_after : ℝ) / ε) ≤
            Nat.ceil (8 * (T : ℝ) ^ 2 * (W_after : ℝ) / ε) + 1)
          (le_trans (le_max_right _ _) (le_max_right _ _))
      have h2 : 8 * (T : ℝ) ^ 2 * (W_after : ℝ) / ε ≤ (K : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
      rw [div_le_iff₀ hε] at h2
      have hsw : (s.W : ℝ) ≤ (W_after : ℝ) := by exact_mod_cast hW_after_ge s hs
      have hcoef : 0 ≤ 8 * (T : ℝ) ^ 2 := by positivity
      calc 8 * (T : ℝ) ^ 2 * (s.W : ℝ)
          ≤ 8 * (T : ℝ) ^ 2 * (W_after : ℝ) := mul_le_mul_of_nonneg_left hsw hcoef
        _ ≤ ε * (K : ℝ) := by linarith
    refine ⟨head :: tail, by simp [hlen], ?_, ?_, ?_, ?_⟩
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | h
      · exact hhead_cov
      · exact hcov s h
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | h
      · exact hhead_KT
      · exact hK_T s h
    · intro i hi
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        exact hhead_N (by simpa using hi)
      | succ i =>
        simp only [List.getElem_cons_succ]
        exact hN_next i (by simpa using hi)
    · intro i j hi hj hij
      cases i with
      | zero =>
        cases j with
        | zero => omega
        | succ j =>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ]
          exact hhead_W (tail[j]'(by simpa using hj)) (List.getElem_mem (by simpa using hj))
      | succ i =>
        cases j with
        | zero => omega
        | succ j =>
          simp only [List.getElem_cons_succ]
          exact hK_W i j (by simpa using hi) (by simpa using hj) (by omega)

/-! ## Section 2: Structural Helpers on Rough Fibers -/

/-- A fiber `f` is *regular* for parameters `(K, W)` if it is a dyadic rough fiber with odd root,
cardinality `n / f.root ≥ K`, and weight `≤ W`. -/
def Fiber.isRegular {n : ℕ} (K W : ℕ) (f : Fiber n) : Prop :=
  Odd f.root ∧
  2 ≤ f.root ∧
  f.elems = (Finset.Icc 1 (n / f.root)).image (f.root * ·) ∧
  f.weight = (n / f.root + 1) / 2 ∧
  K ≤ n / f.root ∧
  f.weight ≤ W

lemma Fiber.isRegular_card {n K W : ℕ} {f : Fiber n} (hf : f.isRegular K W) :
    f.elems.card = n / f.root := by
  obtain ⟨_, h2, he, _, _, _⟩ := hf
  rw [he, Finset.card_image_of_injective _ (mul_right_injective₀ (by omega))]
  simp [Nat.card_Icc]

lemma Fiber.isRegular_card_ge {n K W : ℕ} {f : Fiber n} (hf : f.isRegular K W) :
    K ≤ f.elems.card := by
  rw [Fiber.isRegular_card hf]; exact hf.2.2.2.2.1

lemma Fiber.isRegular_weight_le_card {n K W : ℕ} {f : Fiber n} (hf : f.isRegular K W) (hK : 1 ≤ K) :
    f.weight ≤ f.elems.card := by
  rw [Fiber.isRegular_card hf, hf.2.2.2.1]
  have hge := hf.2.2.2.2.1
  omega

lemma Fiber.isRegular_card_le_two_weight {n K W : ℕ} {f : Fiber n} (hf : f.isRegular K W) :
    f.elems.card ≤ 2 * f.weight := by
  rw [Fiber.isRegular_card hf, hf.2.2.2.1]; omega

lemma Fiber.isRegular_three_weight_le_two_card {n K W : ℕ} {f : Fiber n}
    (hf : f.isRegular K W) (hK : 3 ≤ K) :
    3 * f.weight ≤ 2 * f.elems.card := by
  rw [Fiber.isRegular_card hf, hf.2.2.2.1]
  have hge := hf.2.2.2.2.1
  omega

lemma Fiber.isRegular_inter_le_weight {n K W : ℕ} {f : Fiber n} (hf : f.isRegular K W)
    {A : Finset ℕ} (hprim : IsPrimitive n A) :
    (A ∩ f.elems).card ≤ f.weight := by
  obtain ⟨hodd, h2, he, hw, _, _⟩ := hf
  rw [he, hw]
  exact card_primitive_inter_roughFiber_le hprim hodd (by omega)

lemma multiScaleFibers_isRegular {n : ℕ} (s : ScaleSpec) :
    ∀ f ∈ multiScaleFibers n s.Ps s.K (by have := s.hK; omega), f.isRegular s.K s.W := by
  intro f hf
  obtain ⟨ju, hju, rfl⟩ := (mem_multiScaleFibers_iff (by have := s.hK; omega)).mp hf
  have hodd : Odd ju.2 := multiScaleFibers_odd_roots (by have := s.hK; omega)
    (fun P hP => (s.hP2 P hP).2) _ hf
  have h2 : 2 ≤ ju.2 := hju.2.1
  have hKmul : ju.2 * s.K ≤ n := hju.2.2.1
  have hKdiv : s.K ≤ n / ju.2 := (Nat.le_div_iff_mul_le (by omega)).mpr (by rwa [mul_comm])
  have hWle : (n / ju.2 + 1) / 2 ≤ s.W := mkKeptFiber_weight_le (by have := s.hK; omega) s.hW hju
  exact ⟨hodd, h2, rfl, rfl, hKdiv, hWle⟩

lemma scaleFiber_isRegular {n u K1 W1 K2 W2 : ℕ} {p : Fiber n} {h : Fiber (n / u)}
    (hu : p.root = u) (hp : p.isRegular K1 W1) (hh : h.isRegular K2 W2) :
    (scaleFiber n u (by have := hp.2.1; omega) h).isRegular K2 W2 := by
  subst hu
  obtain ⟨hp_odd, hp2, _, _, _, _⟩ := hp
  obtain ⟨hh_odd, hh2, hh_e, hh_w, hh_K, hh_W⟩ := hh
  have hdiv : n / p.root / h.root = n / (p.root * h.root) := Nat.div_div_eq_div_mul n p.root h.root
  refine ⟨hp_odd.mul hh_odd, ?_, ?_, ?_, ?_, hh_W⟩
  · show 2 ≤ p.root * h.root; nlinarith
  · show h.elems.image (p.root * ·) = (Finset.Icc 1 (n / (p.root * h.root))).image ((p.root * h.root) * ·)
    rw [hh_e, hdiv, Finset.image_image]
    refine Finset.image_congr fun d _ => ?_
    simp [mul_assoc]
  · show h.weight = (n / (p.root * h.root) + 1) / 2
    rw [hh_w, hdiv]
  · show K2 ≤ n / (p.root * h.root)
    rw [← hdiv]; exact hh_K

lemma scaleFiber_elems_sub {n K1 W1 K2 W2 : ℕ} {p : Fiber n} {h : Fiber (n / p.root)}
    (hp : p.isRegular K1 W1) (_hh : h.isRegular K2 W2) :
    (scaleFiber n p.root (by have := hp.2.1; omega) h).elems ⊆ p.elems := by
  have h1 := scaleFiber_elems_sub_parent (n := n) (u := p.root) (by have := hp.2.1; omega) h
  intro x hx
  have hx' := h1 hx
  rw [← hp.2.2.1] at hx'
  exact hx'

lemma foldr_union_mem {n : ℕ} (L : List (Fiber n)) (x : ℕ) :
    x ∈ L.foldr (fun (f : Fiber n) acc => f.elems ∪ acc) ∅ ↔ ∃ f ∈ L, x ∈ f.elems := by
  induction L with
  | nil => simp
  | cons a as ih => simp [List.foldr_cons, Finset.mem_union, ih]

lemma pairwise_disjoint_card_sum {n : ℕ} (L : List (Fiber n))
    (hdisj : L.Pairwise (fun f g => Disjoint f.elems g.elems)) :
    (L.map (fun (f : Fiber n) => f.elems.card)).sum =
      (L.foldr (fun (f : Fiber n) acc => f.elems ∪ acc) ∅).card := by
  induction L with
  | nil => simp
  | cons a as ih =>
    obtain ⟨ha, has⟩ := List.pairwise_cons.mp hdisj
    have hd : Disjoint a.elems (as.foldr (fun (f : Fiber n) acc => f.elems ∪ acc) ∅) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨b, hb, hxb⟩ := (foldr_union_mem as x).mp hx2
      exact Finset.disjoint_left.mp (ha b hb) hx1 hxb
    simp only [List.map_cons, List.sum_cons, List.foldr_cons, Finset.card_union_of_disjoint hd]
    rw [ih has]

lemma pairwise_disjoint_subset_sum_le {n : ℕ} (L : List (Fiber n)) (S : Finset ℕ)
    (hdisj : L.Pairwise (fun f g => Disjoint f.elems g.elems))
    (hsub : ∀ f ∈ L, f.elems ⊆ S) :
    (L.map (fun f => f.elems.card)).sum ≤ S.card := by
  rw [pairwise_disjoint_card_sum L hdisj]
  apply Finset.card_le_card
  intro x hx
  obtain ⟨f, hf, hxf⟩ := (foldr_union_mem L x).mp hx
  exact hsub f hf hxf

lemma list_length_mul_K_le {n K W : ℕ} (L : List (Fiber n))
    (hdisj : L.Pairwise (fun f g => Disjoint f.elems g.elems))
    (hreg : ∀ f ∈ L, f.isRegular K W) :
    L.length * K ≤ n := by
  have h1 : L.length * K ≤ (L.map (fun f => f.elems.card)).sum := by
    induction L with
    | nil => simp
    | cons a as ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons, add_mul, one_mul]
      have ha := Fiber.isRegular_card_ge (hreg a List.mem_cons_self)
      have has := ih (List.pairwise_cons.mp hdisj).2 fun f hf => hreg f (List.mem_cons_of_mem a hf)
      omega
  have h2 : (L.map (fun f => f.elems.card)).sum ≤ (Finset.Icc 1 n).card :=
    pairwise_disjoint_subset_sum_le L (Finset.Icc 1 n) hdisj fun f _ x hx => by
      have := f.elems_sub hx; simp only [Finset.mem_Icc] at this ⊢; omega
  have h3 : (Finset.Icc 1 n).card = n := by simp
  omega

/-- Sort a list of fibers by decreasing weight. -/
def sortFibers {n : ℕ} (L : List (Fiber n)) : List (Fiber n) :=
  L.mergeSort (fun f g => decide (g.weight ≤ f.weight))

lemma sortFibers_perm {n : ℕ} (L : List (Fiber n)) : (sortFibers L).Perm L :=
  List.mergeSort_perm L _

lemma sortFibers_sorted {n : ℕ} (L : List (Fiber n)) :
    (sortFibers L).Pairwise (fun f g => g.weight ≤ f.weight) := by
  unfold sortFibers
  have h := List.pairwise_mergeSort
    (le := fun (f g : Fiber n) => decide (g.weight ≤ f.weight))
    (by intro a b c hab hbc; simp only [decide_eq_true_eq] at hab hbc ⊢; omega)
    (by intro a b; by_cases h : b.weight ≤ a.weight <;> simp [h]; omega)
    L
  exact h.imp fun {a b} hab => of_decide_eq_true hab

lemma sortFibers_disjoint {n : ℕ} {L : List (Fiber n)}
    (hd : L.Pairwise (fun f g => Disjoint f.elems g.elems)) :
    (sortFibers L).Pairwise (fun f g => Disjoint f.elems g.elems) :=
  (sortFibers_perm L).pairwise_iff (fun {_ _} h => h.symm) |>.mpr hd

/-- Build the child fiber list from a parent list `F` and a `ScaleSpec` `s`. -/
def refineFibers {n : ℕ} (F : List (Fiber n)) (s : ScaleSpec) : List (Fiber n) :=
  let raw := F.flatMap fun p =>
    if hp : 1 ≤ p.root then
      (multiScaleFibers (n / p.root) s.Ps s.K (by have := s.hK; omega)).map (scaleFiber n p.root hp)
    else []
  sortFibers raw

lemma refineFibers_disjoint {n K1 W1 : ℕ} {F : List (Fiber n)} {s : ScaleSpec}
    (hdisj : F.Pairwise (fun f g => Disjoint f.elems g.elems))
    (hreg : ∀ f ∈ F, f.isRegular K1 W1) :
    (refineFibers F s).Pairwise (fun f g => Disjoint f.elems g.elems) := by
  apply sortFibers_disjoint
  rw [List.pairwise_flatMap]
  refine ⟨?_, ?_⟩
  · intro p hp
    have hp1 : 1 ≤ p.root := by have := (hreg p hp).2.1; omega
    simp only [hp1, ↓reduceDIte]
    refine List.pairwise_map.mpr ?_
    have hd := multiScaleFibers_pairwise_disjoint (n := n / p.root) (Ps := s.Ps) (K_min := s.K)
      (by have := s.hK; omega) s.hmono
    exact hd.imp fun {_ _} h => scaleFiber_disjoint_of_disjoint hp1 h
  · refine hdisj.imp_of_mem ?_
    intro p1 p2 hp1 hp2 hpd g1 hg1 g2 hg2
    have h1 : 1 ≤ p1.root := by have := (hreg p1 hp1).2.1; omega
    have h2 : 1 ≤ p2.root := by have := (hreg p2 hp2).2.1; omega
    simp only [h1, h2, ↓reduceDIte, List.mem_map] at hg1 hg2
    obtain ⟨c1, hc1, rfl⟩ := hg1
    obtain ⟨c2, hc2, rfl⟩ := hg2
    have hsub1 : (scaleFiber n p1.root h1 c1).elems ⊆ p1.elems :=
      scaleFiber_elems_sub (hreg p1 hp1) (multiScaleFibers_isRegular s c1 hc1)
    have hsub2 : (scaleFiber n p2.root h2 c2).elems ⊆ p2.elems :=
      scaleFiber_elems_sub (hreg p2 hp2) (multiScaleFibers_isRegular s c2 hc2)
    exact hpd.mono hsub1 hsub2

lemma refineFibers_isRegular {n K1 W1 : ℕ} {F : List (Fiber n)} {s : ScaleSpec}
    (hreg : ∀ f ∈ F, f.isRegular K1 W1) :
    ∀ g ∈ refineFibers F s, g.isRegular s.K s.W := by
  intro g hg
  have hg' := (sortFibers_perm _).mem_iff.mp hg
  obtain ⟨p, hp, hgp⟩ := List.mem_flatMap.mp hg'
  have hp1 : 1 ≤ p.root := by have := (hreg p hp).2.1; omega
  simp only [hp1, ↓reduceDIte, List.mem_map] at hgp
  obtain ⟨c, hc, rfl⟩ := hgp
  exact scaleFiber_isRegular rfl (hreg p hp) (multiScaleFibers_isRegular s c hc)

lemma refineFibers_parent {n K1 W1 : ℕ} {F : List (Fiber n)} {s : ScaleSpec}
    (hreg : ∀ f ∈ F, f.isRegular K1 W1) {g : Fiber n} (hg : g ∈ refineFibers F s) :
    ∃ p ∈ F, g.elems ⊆ p.elems ∧ p.root ∣ g.root ∧ p.root < g.root := by
  have hg' := (sortFibers_perm _).mem_iff.mp hg
  obtain ⟨p, hp, hgp⟩ := List.mem_flatMap.mp hg'
  have hp1 : 1 ≤ p.root := by have := (hreg p hp).2.1; omega
  simp only [hp1, ↓reduceDIte, List.mem_map] at hgp
  obtain ⟨c, hc, rfl⟩ := hgp
  have hcreg := multiScaleFibers_isRegular s c hc
  refine ⟨p, hp, scaleFiber_elems_sub (hreg p hp) hcreg, ?_, ?_⟩
  · exact dvd_mul_right p.root c.root
  · show p.root < p.root * c.root
    have h2 : 2 ≤ c.root := hcreg.2.1
    nlinarith

lemma refineFibers_uncov_card_le {n K1 W1 : ℕ} {F : List (Fiber n)} {s : ScaleSpec} {δ : ℝ}
    (hreg : ∀ f ∈ F, f.isRegular K1 W1)
    (hK_ge : s.N0 ≤ K1)
    (hcov : s.covers δ)
    {p : Fiber n} (hp : p ∈ F) :
    ((p.elems \ ((refineFibers F s).foldr (fun g acc => g.elems ∪ acc) ∅)).card : ℝ) ≤
      δ * (p.elems.card : ℝ) := by
  have hp_reg := hreg p hp
  have hp1 : 1 ≤ p.root := by have := hp_reg.2.1; omega
  have hnp_ge : s.N0 ≤ n / p.root := le_trans hK_ge hp_reg.2.2.2.2.1
  let childCov := (multiScaleFibers (n / p.root) s.Ps s.K (by have := s.hK; omega)).foldr
    (fun c acc => c.elems ∪ acc) ∅
  have hsub : p.elems \ ((refineFibers F s).foldr (fun g acc => g.elems ∪ acc) ∅) ⊆
      ((Finset.Icc 1 (n / p.root)) \ childCov).image (p.root * ·) := by
    intro x hx
    obtain ⟨hxp, hxnc⟩ := Finset.mem_sdiff.mp hx
    rw [hp_reg.2.2.1] at hxp
    obtain ⟨d, hd_icc, rfl⟩ := Finset.mem_image.mp hxp
    refine Finset.mem_image.mpr ⟨d, Finset.mem_sdiff.mpr ⟨hd_icc, fun hdc => ?_⟩, rfl⟩
    obtain ⟨c, hc, hdc'⟩ := (foldr_union_mem _ d).mp hdc
    have hg_mem : scaleFiber n p.root hp1 c ∈ refineFibers F s := by
      rw [refineFibers, (sortFibers_perm _).mem_iff]
      refine List.mem_flatMap.mpr ⟨p, hp, ?_⟩
      simp only [hp1, ↓reduceDIte, List.mem_map]
      exact ⟨c, hc, rfl⟩
    have hx_in_g : p.root * d ∈ (scaleFiber n p.root hp1 c).elems :=
      Finset.mem_image.mpr ⟨d, hdc', rfl⟩
    exact hxnc ((foldr_union_mem _ _).mpr ⟨_, hg_mem, hx_in_g⟩)
  have hcard1 : ((p.elems \ ((refineFibers F s).foldr (fun g acc => g.elems ∪ acc) ∅)).card : ℝ) ≤
      (((Finset.Icc 1 (n / p.root)) \ childCov).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
  have hcard2 := hcov (n / p.root) hnp_ge
  rw [Fiber.isRegular_card hp_reg]
  exact hcard1.trans hcard2

/-! ## Section 3: Full Hierarchy Construction and Weight Decay -/

/-- Recursive helper for `mkHierarchy`. -/
def refineChain {n : ℕ} (prev : List (Fiber n)) : List ScaleSpec → List (List (Fiber n))
  | [] => []
  | t :: ts =>
    let curr := refineFibers prev t
    curr :: refineChain curr ts

/-- Cleaner definition of the top-down fiber hierarchy. -/
def mkHierarchy (n : ℕ) : List ScaleSpec → List (List (Fiber n))
  | [] => []
  | s :: rest =>
    let F0 := multiScaleFibers n s.Ps s.K (by have := s.hK; omega)
    F0 :: refineChain F0 rest

lemma refineChain_length {n : ℕ} (prev : List (Fiber n)) (ts : List ScaleSpec) :
    (refineChain prev ts).length = ts.length := by
  induction ts generalizing prev with
  | nil => rfl
  | cons t ts ih => simp [refineChain, ih]

lemma mkHierarchy_length (n : ℕ) (specs : List ScaleSpec) :
    (mkHierarchy n specs).length = specs.length := by
  cases specs with
  | nil => rfl
  | cons s rest => simp [mkHierarchy, refineChain_length]

lemma refineChain_invariants {n K0 W0 : ℕ} (prev : List (Fiber n)) (ts : List ScaleSpec)
    (hdisj0 : prev.Pairwise (fun f g => Disjoint f.elems g.elems))
    (hsort0 : prev.Pairwise (fun f g => g.weight ≤ f.weight))
    (hreg0 : ∀ f ∈ prev, f.isRegular K0 W0) :
    let H := refineChain prev ts
    (∀ d (hd : d < ts.length),
      let hd' : d < H.length := by rw [refineChain_length]; exact hd
      H[d].Pairwise (fun f g => Disjoint f.elems g.elems) ∧
      H[d].Pairwise (fun f g => g.weight ≤ f.weight) ∧
      (∀ f ∈ H[d], f.isRegular ts[d].K ts[d].W)) ∧
    (∀ d (hd : d + 1 < ts.length),
      let hd' : d < H.length := by rw [refineChain_length]; omega
      let hd1' : d + 1 < H.length := by rw [refineChain_length]; exact hd
      ∀ g ∈ H[d + 1], ∃ p ∈ H[d], g.elems ⊆ p.elems ∧ p.root ∣ g.root ∧ p.root < g.root) ∧
    (∀ (h0 : 0 < ts.length),
      let h0' : 0 < H.length := by rw [refineChain_length]; exact h0
      ∀ g ∈ H[0], ∃ p ∈ prev, g.elems ⊆ p.elems ∧ p.root ∣ g.root ∧ p.root < g.root) ∧
    (∀ d (hd : d + 1 < ts.length),
      H[d + 1]'(by rw [refineChain_length]; exact hd) =
        refineFibers (H[d]'(by rw [refineChain_length]; omega)) ts[d + 1]) ∧
    (∀ (h0 : 0 < ts.length),
      H[0]'(by rw [refineChain_length]; exact h0) = refineFibers prev ts[0]) := by
  induction ts generalizing prev K0 W0 with
  | nil =>
    refine ⟨by intro d hd; simp at hd, by intro d hd; simp at hd,
      by intro h0; simp at h0, by intro d hd; simp at hd, by intro h0; simp at h0⟩
  | cons t ts ih =>
    have hd_t : (refineFibers prev t).Pairwise (fun f g => Disjoint f.elems g.elems) :=
      refineFibers_disjoint hdisj0 hreg0
    have hs_t : (refineFibers prev t).Pairwise (fun f g => g.weight ≤ f.weight) :=
      sortFibers_sorted _
    have hr_t : ∀ f ∈ refineFibers prev t, f.isRegular t.K t.W :=
      refineFibers_isRegular hreg0
    obtain ⟨hinv, hpar, hpar0, hstep, hstep0⟩ := ih (refineFibers prev t) hd_t hs_t hr_t
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro d hd
      cases d with
      | zero => exact ⟨hd_t, hs_t, hr_t⟩
      | succ d => exact hinv d (by simpa using hd)
    · intro d hd
      cases d with
      | zero => exact hpar0 (by simpa using hd)
      | succ d => exact hpar d (by simpa using hd)
    · intro _ _ g hg
      exact refineFibers_parent hreg0 hg
    · intro d hd
      cases d with
      | zero => exact hstep0 (by simpa using hd)
      | succ d => exact hstep d (by simpa using hd)
    · intro _; rfl

/-- Ancestor relation: if `H` satisfies one-step parent containment, then any `g ∈ H[d₂]`
with `d₁ < d₂` has an ancestor `p ∈ H[d₁]` with `p.root ∣ g.root` and `p.root < g.root`. -/
lemma hierarchy_ancestor {n : ℕ} (H : List (List (Fiber n)))
    (hstep : ∀ d (hd : d + 1 < H.length),
      ∀ g ∈ H[d + 1], ∃ p ∈ H[d]'(by omega), g.elems ⊆ p.elems ∧ p.root ∣ g.root ∧ p.root < g.root) :
    ∀ d1 d2 (hd1 : d1 < H.length) (hd2 : d2 < H.length), d1 < d2 →
      ∀ g ∈ H[d2], ∃ p ∈ H[d1], p.root ∣ g.root ∧ p.root < g.root := by
  intro d1 d2
  induction d2 with
  | zero => intro _ _ h; omega
  | succ d2 ih =>
    intro hd1 hd2 hlt g hg
    obtain ⟨q, hq, _, hqdvd, hqlt⟩ := hstep d2 hd2 g hg
    by_cases heq : d1 = d2
    · subst heq; exact ⟨q, hq, hqdvd, hqlt⟩
    · obtain ⟨p, hp, hpdvd, hplt⟩ := ih hd1 (by omega) (by omega) q hq
      exact ⟨p, hp, hpdvd.trans hqdvd, lt_trans hplt hqlt⟩

/-- Parent-child weight inequality in natural numbers:
For two consecutive regular fiber lists `F` (parent) and `G` (child, with `3 ≤ K_G`),
if every `g ∈ G` lies inside some `f ∈ F` with `f.root ∣ g.root` and `f.root < g.root`,
then `3 * (V_G + Q_G) ≤ 4 * V_F`. -/
lemma parent_child_weight_ineq {n KF WF KG WG : ℕ}
    (F G : List (Fiber n)) (A : Finset ℕ) (hprim : IsPrimitive n A) (hKG : 3 ≤ KG)
    (hdisjG : G.Pairwise (fun f g => Disjoint f.elems g.elems))
    (hregF : ∀ f ∈ F, f.isRegular KF WF)
    (hregG : ∀ g ∈ G, g.isRegular KG WG)
    (hpar : ∀ g ∈ G, ∃ p ∈ F, g.elems ⊆ p.elems ∧ p.root ∣ g.root ∧ p.root < g.root) :
    open scoped Classical in
    let survF := (Finset.range F.length).filter fun k => ∀ (hk : k < F.length), ¬ F[k].isKilledBy A
    let survG := (Finset.range G.length).filter fun k => ∀ (hk : k < G.length), ¬ G[k].isKilledBy A
    let playedG := (Finset.range G.length).filter fun k => ∀ (hk : k < G.length), G[k].root ∈ A
    3 * ((∑ k ∈ survG, if hk : k < G.length then G[k].weight else 0) +
         (∑ k ∈ playedG, if hk : k < G.length then G[k].weight else 0)) ≤
      4 * (∑ k ∈ survF, if hk : k < F.length then F[k].weight else 0) := by
  classical
  intro survF survG playedG
  have hdisj_SP : Disjoint survG playedG := by
    rw [Finset.disjoint_left]
    intro k hks hkp
    have hkG : k < G.length := Finset.mem_range.mp (Finset.mem_filter.mp hks).1
    have hns := (Finset.mem_filter.mp hks).2 hkG
    have hr := (Finset.mem_filter.mp hkp).2 hkG
    exact hns ⟨G[k].root, hr, dvd_refl _⟩
  let actG := survG ∪ playedG
  have hsum_act : (∑ k ∈ survG, if hk : k < G.length then G[k].weight else 0) +
      (∑ k ∈ playedG, if hk : k < G.length then G[k].weight else 0) =
      ∑ k ∈ actG, if hk : k < G.length then G[k].weight else 0 :=
    (Finset.sum_union hdisj_SP).symm
  -- Assign each k ∈ actG a parent index parentIdx k ∈ survF
  have hpar_surv : ∀ k ∈ actG, ∃ i ∈ survF,
      ∀ (hi : i < F.length) (hk : k < G.length), G[k].elems ⊆ F[i].elems := by
    intro k hk_act
    have hkG : k < G.length := by
      rcases Finset.mem_union.mp hk_act with h | h <;>
        exact Finset.mem_range.mp (Finset.mem_filter.mp h).1
    obtain ⟨p, hpF, hsub, hdvd, hlt⟩ := hpar G[k] (List.getElem_mem hkG)
    obtain ⟨i, hiF, rfl⟩ := List.getElem_of_mem hpF
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hiF, fun _ hkill => ?_⟩,
      fun _ _ => hsub⟩
    obtain ⟨a, haA, hadvd⟩ := hkill
    have ha_le : a ≤ F[i].root := Nat.le_of_dvd (by have := (hregF _ hpF).2.1; omega) hadvd
    have hag : a ∣ G[k].root := hadvd.trans hdvd
    rcases Finset.mem_union.mp hk_act with hks | hkp
    · exact (Finset.mem_filter.mp hks).2 hkG ⟨a, haA, hag⟩
    · have hgA : G[k].root ∈ A := (Finset.mem_filter.mp hkp).2 hkG
      exact hprim.2 a haA G[k].root hgA (by omega) hag
  let parentIdx (k : ℕ) : ℕ :=
    if h : k ∈ actG then (hpar_surv k h).choose else 0
  have hparent_mem : ∀ k ∈ actG, parentIdx k ∈ survF := fun k hk => by
    simp only [parentIdx, hk, ↓reduceDIte]
    exact (hpar_surv k hk).choose_spec.1
  have hparent_sub : ∀ k ∈ actG, ∀ (hk : k < G.length) (hi : parentIdx k < F.length),
      G[k].elems ⊆ F[parentIdx k].elems := fun k hk hkG hi => by
    have hp := (hpar_surv k hk).choose_spec.2
    have heq : parentIdx k = (hpar_surv k hk).choose := dite_eq_left hk
    have hcho : (hpar_surv k hk).choose < F.length := heq ▸ hi
    simpa [heq] using hp hcho hkG
  -- Bound 3 * ∑_{k ∈ actG} weight(G[k]) ≤ 2 * ∑_{k ∈ actG} card(G[k].elems)
  have hwt_to_card : 3 * (∑ k ∈ actG, if hk : k < G.length then G[k].weight else 0) ≤
      2 * (∑ k ∈ actG, if hk : k < G.length then G[k].elems.card else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have hkG : k < G.length := by
      rcases Finset.mem_union.mp hk with h | h <;>
        exact Finset.mem_range.mp (Finset.mem_filter.mp h).1
    simp only [hkG, ↓reduceDIte]
    exact Fiber.isRegular_three_weight_le_two_card (hregG G[k] (List.getElem_mem hkG)) hKG
  -- Group actG by parentIdx into survF
  have hgroup : ∑ k ∈ actG, (if hk : k < G.length then G[k].elems.card else 0) ≤
      ∑ i ∈ survF, (if hi : i < F.length then F[i].elems.card else 0) := by
    rw [← Finset.sum_fiberwise_of_maps_to hparent_mem]
    refine Finset.sum_le_sum fun i hi => ?_
    have hiF : i < F.length := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    simp only [hiF, ↓reduceDIte]
    let fib := actG.filter (fun k => parentIdx k = i)
    have hdisj_fib : Set.PairwiseDisjoint (fib : Set ℕ)
        (fun k => if hk : k < G.length then G[k].elems else ∅) := by
      intro k1 hk1 k2 hk2 hne
      dsimp [Function.onFun]
      have hk1G : k1 < G.length := by
        rcases Finset.mem_union.mp (Finset.mem_filter.mp hk1).1 with h | h <;>
          exact Finset.mem_range.mp (Finset.mem_filter.mp h).1
      have hk2G : k2 < G.length := by
        rcases Finset.mem_union.mp (Finset.mem_filter.mp hk2).1 with h | h <;>
          exact Finset.mem_range.mp (Finset.mem_filter.mp h).1
      simp only [hk1G, hk2G, ↓reduceDIte]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact List.pairwise_iff_getElem.mp hdisjG k1 k2 hk1G hk2G hlt
      · exact (List.pairwise_iff_getElem.mp hdisjG k2 k1 hk2G hk1G hgt).symm
    have hsub_fib : fib.biUnion (fun k => if hk : k < G.length then G[k].elems else ∅) ⊆ F[i].elems := by
      intro x hx
      obtain ⟨k, hk, hxk⟩ := Finset.mem_biUnion.mp hx
      have hka := (Finset.mem_filter.mp hk).1
      have hpeq : parentIdx k = i := (Finset.mem_filter.mp hk).2
      have hkG : k < G.length := by
        rcases Finset.mem_union.mp hka with h | h <;>
          exact Finset.mem_range.mp (Finset.mem_filter.mp h).1
      simp only [hkG, ↓reduceDIte] at hxk
      have hsub := hparent_sub k hka hkG (hpeq.symm ▸ hiF)
      have heq_f : F[parentIdx k]'(hpeq.symm ▸ hiF) = F[i] := by congr 1
      rw [heq_f] at hsub
      exact hsub hxk
    have hcard_eq : (∑ k ∈ fib, (if hk : k < G.length then G[k].elems.card else 0)) =
        (fib.biUnion (fun k => if hk : k < G.length then G[k].elems else ∅)).card := by
      rw [Finset.card_biUnion hdisj_fib]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hkG : k < G.length <;> simp [hkG]
    rw [hcard_eq]
    exact Finset.card_le_card hsub_fib
  -- Bound ∑_{i ∈ survF} card(F[i].elems) ≤ 2 * ∑_{i ∈ survF} weight(F[i])
  have hcard_to_wt : ∑ i ∈ survF, (if hi : i < F.length then F[i].elems.card else 0) ≤
      2 * (∑ i ∈ survF, if hi : i < F.length then F[i].weight else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hiF : i < F.length := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    simp only [hiF, ↓reduceDIte]
    exact Fiber.isRegular_card_le_two_weight (hregF F[i] (List.getElem_mem hiF))
  rw [hsum_act]
  omega

/-! ## Section 4: Main Theorem (`L(n) = o(n)` and Disproof of Erdős #872 Part (i)) -/

/-- **Erdős Problem #872, Part (i) — Unconditional Disproof (`L(n) = o(n)`):**
For every `ε > 0`, eventually `L(n) < ε * n`. -/
theorem erdos_872_o_n :
    ∀ ε > (0 : ℝ), ∀ᶠ n in Filter.atTop, (L n : ℝ) < ε * (n : ℝ) := by
  classical
  intro ε hε
  -- Step 1: Pick depth T ≥ 1 with (2 / 3)^(T - 1) ≤ ε / 8
  obtain ⟨T0, hT0⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 8 by positivity)
    (by norm_num : (2 / 3 : ℝ) < 1)
  let T : ℕ := T0 + 1
  have hT_pos : 1 ≤ T := by omega
  have hT_posR : (0 : ℝ) < T := by exact_mod_cast hT_pos
  have hpow_T : (2 / 3 : ℝ) ^ (T - 1) ≤ ε / 8 := by simpa [T] using hT0.le
  let δ : ℝ := ε / (8 * (T : ℝ))
  have hδ : 0 < δ := by positivity
  -- Step 2: Construct T-depth ScaleSpec list bottom-up
  obtain ⟨specs, hlen, hcov, hK_T, hN_next, hK_W⟩ := build_specs ε δ hε hδ T hT_pos T
  let sumW : ℕ := specs.foldr (fun s acc => s.W + acc) 0
  have hsumW_eq : ∀ L : List ScaleSpec,
      L.foldr (fun s acc => s.W + acc) 0 = ∑ i : Fin L.length, L[i.1].W := by
    intro L; induction L with
    | nil => simp
    | cons a as ih =>
      simp only [List.foldr_cons, List.length_cons, Fin.sum_univ_succ, Fin.val_zero,
        List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ, ih]
  let N_final : ℕ := max (max 1 (specs[0]'(by rw [hlen]; omega)).N0)
    (Nat.ceil (8 * (sumW : ℝ) / ε) + 1)
  filter_upwards [Filter.eventually_ge_atTop N_final] with n hn
  have hn_pos : 1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn_posR : (0 : ℝ) < n := by exact_mod_cast hn_pos
  have hn_ge_N0 : (specs[0]'(by rw [hlen]; omega)).N0 ≤ n :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hsumW_le : (sumW : ℝ) ≤ (ε / 8) * (n : ℝ) := by
    have h1 : 8 * (sumW : ℝ) / ε ≤ (n : ℝ) := by
      have hceil : Nat.ceil (8 * (sumW : ℝ) / ε) ≤ n := by
        have := le_trans (le_max_right _ _) hn; omega
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast hceil)
    rw [div_le_iff₀ hε] at h1; linarith
  -- Step 3: Build top-down fiber hierarchy H = [F_0, ..., F_{T-1}]
  let H := mkHierarchy n specs
  have hH_len : H.length = T := by rw [mkHierarchy_length, hlen]
  have hspecs_ne : specs ≠ [] := by intro h; rw [h] at hlen; simp at hlen
  have hH_props :
      (∀ d (hd : d < T),
        H[d]'(by rw [hH_len]; exact hd) |>.Pairwise (fun f g => Disjoint f.elems g.elems)) ∧
      (∀ d (hd : d < T),
        H[d]'(by rw [hH_len]; exact hd) |>.Pairwise (fun f g => g.weight ≤ f.weight)) ∧
      (∀ d (hd : d < T),
        ∀ f ∈ H[d]'(by rw [hH_len]; exact hd),
          f.isRegular (specs[d]'(by rw [hlen]; exact hd)).K (specs[d]'(by rw [hlen]; exact hd)).W) ∧
      (∀ d (hd : d + 1 < T),
        ∀ g ∈ H[d + 1]'(by rw [hH_len]; exact hd),
          ∃ p ∈ H[d]'(by rw [hH_len]; omega), g.elems ⊆ p.elems ∧ p.root ∣ g.root ∧ p.root < g.root) ∧
      (∀ d (hd : d + 1 < T),
        H[d + 1]'(by rw [hH_len]; exact hd) =
          refineFibers (H[d]'(by rw [hH_len]; omega)) (specs[d + 1]'(by rw [hlen]; exact hd))) ∧
      (H[0]'(by rw [hH_len]; omega) =
        multiScaleFibers n (specs[0]'(by rw [hlen]; omega)).Ps
          (specs[0]'(by rw [hlen]; omega)).K
          (by have := (specs[0]'(by rw [hlen]; omega)).hK; omega)) := by
    obtain ⟨s0, rest, hsp⟩ := List.exists_cons_of_ne_nil hspecs_ne
    have hrl : rest.length + 1 = T := by rw [hsp] at hlen; simpa using hlen
    let F0 := multiScaleFibers n s0.Ps s0.K (by have := s0.hK; omega)
    have hF0_d : F0.Pairwise (fun f g => Disjoint f.elems g.elems) :=
      multiScaleFibers_pairwise_disjoint (by have := s0.hK; omega) s0.hmono
    have hF0_s : F0.Pairwise (fun f g => g.weight ≤ f.weight) :=
      multiScaleFibers_pairwise_sorted (by have := s0.hK; omega)
    have hF0_r : ∀ f ∈ F0, f.isRegular s0.K s0.W := multiScaleFibers_isRegular s0
    obtain ⟨hinv, hpar, hpar0, hstep, hstep0⟩ := refineChain_invariants F0 rest hF0_d hF0_s hF0_r
    have hHeq : H = F0 :: refineChain F0 rest := by simp [H, hsp, mkHierarchy, F0]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro d hd; cases d with
      | zero => simpa [hHeq] using hF0_d
      | succ d => simpa [hHeq] using (hinv d (by omega)).1
    · intro d hd; cases d with
      | zero => simpa [hHeq] using hF0_s
      | succ d => simpa [hHeq] using (hinv d (by omega)).2.1
    · intro d hd; cases d with
      | zero => simpa [hHeq, hsp] using hF0_r
      | succ d => simpa [hHeq, hsp] using (hinv d (by omega)).2.2
    · intro d hd; cases d with
      | zero => simpa [hHeq] using hpar0 (by omega)
      | succ d => simpa [hHeq] using hpar d (by omega)
    · intro d hd; cases d with
      | zero => simpa [hHeq, hsp] using hstep0 (by omega)
      | succ d => simpa [hHeq, hsp] using hstep d (by omega)
    · simp [hHeq, hsp, F0]
  obtain ⟨hH_disj, hH_sort, hH_reg, hH_par, hH_step, hH_zero⟩ := hH_props
  -- Step 4: Build flat priority list across depths 0..T-1 and apply L_le_of_strategy
  let priority : List ℕ := H.flatMap (fun F => F.map (·.root))
  let σ := priorityStrategy (n := n) priority
  let B : ℕ := Nat.floor ((5 / 8 : ℝ) * ε * (n : ℝ))
  suffices hL_le : L n ≤ B by
    have h1 : (L n : ℝ) ≤ (B : ℝ) := by exact_mod_cast hL_le
    have h2 : (B : ℝ) ≤ (5 / 8 : ℝ) * ε * (n : ℝ) := Nat.floor_le (by positivity)
    linarith [mul_pos hε hn_posR]
  refine L_le_of_strategy (priorityStrategy_valid priority) fun ms hplay => ?_
  -- Goal: ms.toFinset.card ≤ B, equivalent to (ms.toFinset.card : ℝ) ≤ (5/8) * ε * n
  suffices hcardR : (ms.toFinset.card : ℝ) ≤ (5 / 8 : ℝ) * ε * (n : ℝ) by
    exact Nat.le_floor hcardR
  let A := ms.toFinset
  have hprim : IsPrimitive n A := isShortenerPlay_start_isPrimitive (priorityStrategy_valid _) hplay
  -- Helper: prefix/suffix split of priority at depth d
  let earlier (d : ℕ) : List ℕ := (H.take d).flatMap (fun F => F.map (·.root))
  let later (d : ℕ) : List ℕ := (H.drop (d + 1)).flatMap (fun F => F.map (·.root))
  have hprio_split : ∀ d (hd : d < T),
      priority = earlier d ++ (H[d]'(by rw [hH_len]; exact hd)).map (·.root) ++ later d := by
    intro d hd
    have hsplit : H = H.take d ++ H[d]'(by rw [hH_len]; exact hd) :: H.drop (d + 1) := by
      have h1 := List.take_append_drop d H
      have h2 : H.drop d = H[d]'(by rw [hH_len]; exact hd) :: H.drop (d + 1) :=
        List.drop_eq_getElem_cons (by rw [hH_len]; exact hd)
      rw [h2] at h1; exact h1.symm
    have hflat := congrArg (List.flatMap (fun F => F.map (·.root))) hsplit
    calc priority = List.flatMap (fun F => F.map (·.root)) H := rfl
      _ = List.flatMap (fun F => F.map (·.root)) (H.take d ++ H[d]'(by rw [hH_len]; exact hd) :: H.drop (d + 1)) := hflat
      _ = earlier d ++ (H[d]'(by rw [hH_len]; exact hd)).map (·.root) ++ later d := by
          simp only [earlier, later, List.flatMap_append, List.flatMap_cons, List.append_assoc]
  -- Define surviving/played weight sums at depth d
  let surv (d : ℕ) (hd : d < T) : Finset ℕ :=
    let F := H[d]'(by rw [hH_len]; exact hd)
    (Finset.range F.length).filter fun k => ∀ (hk : k < F.length), ¬ F[k].isKilledBy A
  let played (d : ℕ) (hd : d < T) : Finset ℕ :=
    let F := H[d]'(by rw [hH_len]; exact hd)
    (Finset.range F.length).filter fun k => ∀ (hk : k < F.length), F[k].root ∈ A
  let V (d : ℕ) (hd : d < T) : ℕ :=
    let F := H[d]'(by rw [hH_len]; exact hd)
    ∑ k ∈ surv d hd, if hk : k < F.length then F[k].weight else 0
  let Q (d : ℕ) (hd : d < T) : ℕ :=
    let F := H[d]'(by rw [hH_len]; exact hd)
    ∑ k ∈ played d hd, if hk : k < F.length then F[k].weight else 0
  let E (d : ℕ) (hd : d < T) : ℕ :=
    (1 + (earlier d).length) * (specs[d]'(by rw [hlen]; exact hd)).W
  -- Phase majorization at every depth d < T
  have hphase : ∀ d (hd : d < T), V d hd ≤ E d hd + Q d hd := by
    intro d hd
    have hplay_d : IsShortenerPlay
        (priorityStrategy (earlier d ++ (H[d]'(by rw [hH_len]; exact hd)).map (·.root) ++ later d))
        (startPos n) true ms := by
      rwa [← hprio_split d hd]
    have hearlier : ∀ r ∈ earlier d, ∀ f ∈ H[d]'(by rw [hH_len]; exact hd), ¬ (f.root ∣ r) := by
      intro r hr f hf hdvd
      obtain ⟨p_list, hp_mem, hr_map⟩ := List.mem_flatMap.mp hr
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr_map
      obtain ⟨d1, hd1_take, hd1_eq⟩ := List.getElem_of_mem hp_mem
      have hd1_lt_d : d1 < d := by rw [List.length_take] at hd1_take; exact lt_of_lt_of_le hd1_take (min_le_left _ _)
      have hd1_H : d1 < H.length := by rw [hH_len]; omega
      have hpeq : H[d1] = p_list := by simpa [List.getElem_take] using hd1_eq
      have hp_in : p ∈ H[d1] := hpeq.symm ▸ hp
      have hstep' : ∀ j (hj : j + 1 < H.length),
          ∀ g ∈ H[j + 1], ∃ q ∈ H[j]'(by omega), g.elems ⊆ q.elems ∧ q.root ∣ g.root ∧ q.root < g.root :=
        fun j hj => hH_par j (by rw [hH_len] at hj; exact hj)
      obtain ⟨anc, hanc_in, hanc_dvd, hanc_lt⟩ :=
        hierarchy_ancestor H hstep' d1 d hd1_H (by rw [hH_len]; exact hd) hd1_lt_d f hf
      have hdisj1 := hH_disj d1 (by rw [hH_len] at hd1_H; exact hd1_H)
      have hanc_dvd_p : anc.root ∣ p.root := hanc_dvd.trans hdvd
      have hp_icc : p.root ∈ Finset.Icc 2 n := p.elems_sub p.root_mem
      have hp_in_anc : p.root ∈ anc.elems := anc.upward_closed p.root hp_icc hanc_dvd_p
      obtain ⟨i1, hi1, rfl⟩ := List.getElem_of_mem hanc_in
      obtain ⟨i2, hi2, rfl⟩ := List.getElem_of_mem hp_in
      have hi_eq : i1 = i2 := by
        by_contra hne
        have hdisj_ap : Disjoint H[d1][i1].elems H[d1][i2].elems := by
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact List.pairwise_iff_getElem.mp hdisj1 i1 i2 hi1 hi2 hlt
          · exact (List.pairwise_iff_getElem.mp hdisj1 i2 i1 hi2 hi1 hgt).symm
        exact Finset.disjoint_left.mp hdisj_ap hp_in_anc H[d1][i2].root_mem
      have hroot_eq : H[d1][i1].root = H[d1][i2].root := by subst hi_eq; rfl
      have hpr_pos : 0 < H[d1][i2].root := by
        have := (Finset.mem_Icc.mp hp_icc).1; omega
      have hf_le_p : f.root ≤ H[d1][i2].root := Nat.le_of_dvd hpr_pos hdvd
      omega
    exact phase_majorization (earlier d) (later d) (H[d]'(by rw [hH_len]; exact hd))
      (specs[d]'(by rw [hlen]; exact hd)).W (hH_disj d hd) (hH_sort d hd)
      (fun f hf => (hH_reg d hd f hf).2.2.2.2.2) hearlier hplay_d
  -- Bound E d ≤ W_d + (ε / (8 * T)) * n
  have hE_bound : ∀ d (hd : d < T),
      (E d hd : ℝ) ≤ ((specs[d]'(by rw [hlen]; exact hd)).W : ℝ) + (ε / (8 * (T : ℝ))) * (n : ℝ) := by
    intro d hd
    have hlen_ear : (earlier d).length = ∑ j ∈ Finset.range d,
        if hj : j < T then (H[j]'(by rw [hH_len]; exact hj)).length else 0 := by
      have haux : ∀ L : List (List (Fiber n)),
          (L.flatMap (fun F => F.map (·.root))).length =
          ∑ j ∈ Finset.range L.length, if hj : j < L.length then L[j].length else 0 := by
        intro L; induction L with
        | nil => simp
        | cons a as ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons,
            ih, Finset.sum_range_succ']
          simp [add_comm]
      have h := haux (H.take d)
      have htk : (H.take d).length = d := List.length_take_of_le (by rw [hH_len]; omega)
      have hsum_eq : (∑ j ∈ Finset.range (H.take d).length,
            if hj : j < (H.take d).length then (H.take d)[j].length else 0) =
          ∑ j ∈ Finset.range d,
            if hj : j < T then (H[j]'(by rw [hH_len]; exact hj)).length else 0 := by
        refine Finset.sum_nbij id ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_range, htk] at hj; exact Finset.mem_range.mpr hj
        · intro a _ b _ hab; exact hab
        · intro j hj; refine ⟨j, ?_, rfl⟩
          simp only [Finset.mem_coe, Finset.mem_range] at hj ⊢; rw [htk]; exact hj
        · intro j hj
          have hjtk : j < (H.take d).length := Finset.mem_range.mp hj
          have hjd : j < d := by rwa [htk] at hjtk
          have hjT : j < T := by omega
          have hjH : j < H.length := by omega
          simp [hjT, hjd, hjH, List.getElem_take]
      exact h.trans hsum_eq
    have hterm : ∀ j ∈ Finset.range d,
        ((if hj : j < T then (H[j]'(by rw [hH_len]; exact hj)).length else 0 : ℕ) : ℝ) *
          ((specs[d]'(by rw [hlen]; exact hd)).W : ℝ) ≤ (ε / (8 * (T : ℝ) ^ 2)) * (n : ℝ) := by
      intro j hj
      have hjd : j < d := Finset.mem_range.mp hj
      have hjT : j < T := by omega
      simp only [hjT, ↓reduceDIte]
      have hlen_mul : ((H[j]'(by rw [hH_len]; exact hjT)).length : ℝ) *
          ((specs[j]'(by rw [hlen]; exact hjT)).K : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast list_length_mul_K_le (H[j]'(by rw [hH_len]; exact hjT)) (hH_disj j hjT) (hH_reg j hjT)
      have hKW : 8 * (T : ℝ) ^ 2 * ((specs[d]'(by rw [hlen]; exact hd)).W : ℝ) ≤
          ε * ((specs[j]'(by rw [hlen]; exact hjT)).K : ℝ) :=
        hK_W j d (by rw [hlen]; exact hjT) (by rw [hlen]; exact hd) hjd
      have hKj_pos : (0 : ℝ) < (specs[j]'(by rw [hlen]; exact hjT)).K := by
        exact_mod_cast (by have := (specs[j]'(by rw [hlen]; exact hjT)).hK; omega : 0 < _)
      have h1 : ((specs[d]'(by rw [hlen]; exact hd)).W : ℝ) ≤
          (ε / (8 * (T : ℝ) ^ 2)) * ((specs[j]'(by rw [hlen]; exact hjT)).K : ℝ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        linarith
      calc ((H[j]'(by rw [hH_len]; exact hjT)).length : ℝ) * ((specs[d]'(by rw [hlen]; exact hd)).W : ℝ)
          ≤ ((H[j]'(by rw [hH_len]; exact hjT)).length : ℝ) *
              ((ε / (8 * (T : ℝ) ^ 2)) * ((specs[j]'(by rw [hlen]; exact hjT)).K : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (ε / (8 * (T : ℝ) ^ 2)) *
              (((H[j]'(by rw [hH_len]; exact hjT)).length : ℝ) * ((specs[j]'(by rw [hlen]; exact hjT)).K : ℝ)) := by ring
        _ ≤ (ε / (8 * (T : ℝ) ^ 2)) * (n : ℝ) :=
            mul_le_mul_of_nonneg_left hlen_mul (by positivity)
    have hsum_le := Finset.sum_le_sum hterm
    rw [← Finset.sum_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_le
    have hdt : (d : ℝ) ≤ (T : ℝ) := by exact_mod_cast (show d ≤ T by omega)
    have hsum_simp : (d : ℝ) * ((ε / (8 * (T : ℝ) ^ 2)) * (n : ℝ)) ≤ (ε / (8 * (T : ℝ))) * (n : ℝ) := by
      have : (T : ℝ) * ((ε / (8 * (T : ℝ) ^ 2)) * (n : ℝ)) = (ε / (8 * (T : ℝ))) * (n : ℝ) := by
        field_simp [hT_posR.ne']
      calc (d : ℝ) * ((ε / (8 * (T : ℝ) ^ 2)) * (n : ℝ))
          ≤ (T : ℝ) * ((ε / (8 * (T : ℝ) ^ 2)) * (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hdt (by positivity)
        _ = (ε / (8 * (T : ℝ))) * (n : ℝ) := this
    dsimp [E]; push_cast
    rw [hlen_ear]; push_cast
    linarith
  -- Step 5: Exponential decay of V d
  have hV0_le : (V 0 (by omega) : ℝ) ≤ (n : ℝ) := by
    have h1 : V 0 (by omega) ≤ ((H[0]'(by rw [hH_len]; omega)).map (fun f => f.elems.card)).sum := by
      calc V 0 (by omega)
          ≤ ∑ k ∈ Finset.range (H[0]'(by rw [hH_len]; omega)).length,
              if hk : k < (H[0]'(by rw [hH_len]; omega)).length
              then (H[0]'(by rw [hH_len]; omega))[k].weight else 0 :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ ≤ ∑ k ∈ Finset.range (H[0]'(by rw [hH_len]; omega)).length,
              if hk : k < (H[0]'(by rw [hH_len]; omega)).length
              then (H[0]'(by rw [hH_len]; omega))[k].elems.card else 0 := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hkF := Finset.mem_range.mp hk
            simp only [hkF, ↓reduceDIte]
            exact Fiber.isRegular_weight_le_card (hH_reg 0 (by omega) _ (List.getElem_mem hkF))
              (by have := (specs[0]'(by rw [hlen]; omega)).hK; omega)
        _ = ((H[0]'(by rw [hH_len]; omega)).map (fun f => f.elems.card)).sum := by
            have haux : ∀ (L : List (Fiber n)),
                (∑ k ∈ Finset.range L.length, if hk : k < L.length then L[k].elems.card else 0) =
                (L.map (fun f => f.elems.card)).sum := by
              intro L; induction L with
              | nil => simp
              | cons a as ih =>
                simp only [List.length_cons, List.map_cons, List.sum_cons, Finset.sum_range_succ']
                simp [ih, add_comm]
            exact haux _
    have h2 : ((H[0]'(by rw [hH_len]; omega)).map (fun f => f.elems.card)).sum ≤ (Finset.Icc 1 n).card :=
      pairwise_disjoint_subset_sum_le _ (Finset.Icc 1 n) (hH_disj 0 (by omega)) fun f _ x hx => by
        have := f.elems_sub hx; simp only [Finset.mem_Icc] at this ⊢; omega
    exact_mod_cast h1.trans (h2.trans (by simp))
  have hV_step : ∀ d (hd : d + 1 < T),
      (V (d + 1) hd : ℝ) ≤ (2 / 3 : ℝ) * (V d (by omega) : ℝ) + (E (d + 1) hd : ℝ) := by
    intro d hd
    have hpc := parent_child_weight_ineq (H[d]'(by rw [hH_len]; omega)) (H[d + 1]'(by rw [hH_len]; exact hd))
      A hprim (specs[d + 1]'(by rw [hlen]; exact hd)).hK (hH_disj (d + 1) hd)
      (hH_reg d (by omega)) (hH_reg (d + 1) hd) (hH_par d hd)
    have hph := hphase (d + 1) hd
    have hnat : 6 * V (d + 1) hd ≤ 4 * V d (by omega) + 3 * E (d + 1) hd := by
      change 3 * (V (d + 1) hd + Q (d + 1) hd) ≤ 4 * V d (by omega) at hpc
      omega
    have hR : 6 * (V (d + 1) hd : ℝ) ≤ 4 * (V d (by omega) : ℝ) + 3 * (E (d + 1) hd : ℝ) := by
      exact_mod_cast hnat
    have hEnn : (0 : ℝ) ≤ (E (d + 1) hd : ℝ) := by positivity
    linarith
  have hV_decay : ∀ d (hd : d < T),
      (V d hd : ℝ) ≤ (2 / 3 : ℝ) ^ d * (n : ℝ) +
        ∑ m ∈ Finset.range (d + 1),
          if hm : m < T then (E m hm : ℝ) else 0 := by
    intro d
    induction d with
    | zero =>
      intro hd
      have hsing : (∑ m ∈ Finset.range 1, if hm : m < T then (E m hm : ℝ) else 0) = (E 0 hd : ℝ) := by
        simp [hd]
      rw [pow_zero, one_mul, hsing]
      have hEnn : (0 : ℝ) ≤ E 0 hd := by positivity
      linarith
    | succ d ih =>
      intro hd
      have hst := hV_step d hd
      have hih := ih (by omega)
      have hpow : (2 / 3 : ℝ) ^ (d + 1) = (2 / 3 : ℝ) * (2 / 3 : ℝ) ^ d := by ring
      have hsum_split : (∑ m ∈ Finset.range (d + 2), if hm : m < T then (E m hm : ℝ) else 0) =
          (∑ m ∈ Finset.range (d + 1), if hm : m < T then (E m hm : ℝ) else 0) + (E (d + 1) hd : ℝ) := by
        rw [Finset.sum_range_succ, dite_eq_left hd]
      have hsum_nn : 0 ≤ ∑ m ∈ Finset.range (d + 1), if hm : m < T then (E m hm : ℝ) else 0 :=
        Finset.sum_nonneg fun m _ => by by_cases hm : m < T <;> simp [hm]
      rw [hpow, hsum_split]
      linarith
  have hVT_le : (V (T - 1) (by omega) : ℝ) ≤ (3 / 8 : ℝ) * ε * (n : ℝ) := by
    have hd := hV_decay (T - 1) (by omega)
    have hsumE : (∑ m ∈ Finset.range T, if hm : m < T then (E m hm : ℝ) else 0) ≤
        (sumW : ℝ) + (ε / 8) * (n : ℝ) := by
      have h1 : (∑ m ∈ Finset.range T, if hm : m < T then (E m hm : ℝ) else 0) ≤
          ∑ m ∈ Finset.range T,
            ((if hm : m < T then ((specs[m]'(by rw [hlen]; exact hm)).W : ℝ) else 0) +
             (ε / (8 * (T : ℝ))) * (n : ℝ)) := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hmT : m < T := Finset.mem_range.mp hm
        simp only [hmT, ↓reduceDIte]
        exact hE_bound m hmT
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
      have hW_sum : (∑ m ∈ Finset.range T,
          if hm : m < T then ((specs[m]'(by rw [hlen]; exact hm)).W : ℝ) else 0) = (sumW : ℝ) := by
        dsimp [sumW]
        rw [hsumW_eq specs, Nat.cast_sum]
        symm
        calc (∑ i : Fin specs.length, (specs[i.1].W : ℝ))
            = ∑ m ∈ Finset.range specs.length,
                if hm : m < specs.length then (specs[m].W : ℝ) else 0 := by
              rw [Finset.sum_fin_eq_sum_range]
          _ = ∑ m ∈ Finset.range T,
                if hm : m < T then ((specs[m]'(by rw [hlen]; exact hm)).W : ℝ) else 0 := by
              refine Finset.sum_nbij id ?_ ?_ ?_ ?_
              · intro m hm; simp only [Finset.mem_range] at hm ⊢; exact hlen ▸ hm
              · intro a _ b _ hab; exact hab
              · intro m hm; refine ⟨m, ?_, rfl⟩
                simp only [Finset.mem_coe, Finset.mem_range] at hm ⊢; exact hlen.symm ▸ hm
              · intro m hm
                have hms : m < specs.length := Finset.mem_range.mp hm
                have hmT : m < T := by omega
                simp [hms, hmT]
      have hTmul : (T : ℝ) * ((ε / (8 * (T : ℝ))) * (n : ℝ)) = (ε / 8) * (n : ℝ) := by
        field_simp [hT_posR.ne']
      linarith
    have hT_eq : T - 1 + 1 = T := by omega
    rw [hT_eq] at hd
    have hpow_mul : (2 / 3 : ℝ) ^ (T - 1) * (n : ℝ) ≤ (ε / 8) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hpow_T (by positivity)
    linarith
  -- Step 6: 4-bucket decomposition of A
  let unionF (d : ℕ) (hd : d < T) : Finset ℕ :=
    (H[d]'(by rw [hH_len]; exact hd)).foldr (fun f acc => f.elems ∪ acc) ∅
  let bucket1 : Finset ℕ := (Finset.Icc 1 n) \ unionF 0 (by omega)
  let bucket2 : Finset ℕ := (Finset.range (T - 1)).biUnion fun d =>
    if hd : d + 1 < T then (unionF d (by omega)) \ (unionF (d + 1) hd) else ∅
  let bucket3 : Finset ℕ := (Finset.range T).biUnion fun d =>
    if hd : d < T then
      (H[d]'(by rw [hH_len]; exact hd)).foldr
        (fun f acc => (if f.isKilledBy A then A ∩ f.elems else ∅) ∪ acc) ∅
    else ∅
  let bucket4 : Finset ℕ :=
    (surv (T - 1) (by omega)).biUnion fun k =>
      if hk : k < (H[T - 1]'(by rw [hH_len]; omega)).length
      then A ∩ (H[T - 1]'(by rw [hH_len]; omega))[k].elems else ∅
  have hA_sub : A ⊆ bucket1 ∪ bucket2 ∪ bucket3 ∪ bucket4 := by
    intro a haA
    have ha_icc : a ∈ Finset.Icc 1 n := by
      have := hprim.1 haA; simp only [Finset.mem_Icc] at this ⊢; omega
    by_cases h0 : a ∈ unionF 0 (by omega)
    · -- Either a falls in some gap (bucket2), or a ∈ unionF (T-1)
      by_cases hgap : ∃ d, ∃ (hd : d + 1 < T), a ∈ unionF d (by omega) ∧ a ∉ unionF (d + 1) hd
      · obtain ⟨d, hd, h1, h2⟩ := hgap
        have hmem2 : a ∈ bucket2 := Finset.mem_biUnion.mpr ⟨d, Finset.mem_range.mpr (by omega),
          by simp only [hd, ↓reduceDIte]; exact Finset.mem_sdiff.mpr ⟨h1, h2⟩⟩
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hmem2))
      · push Not at hgap
        have hall : ∀ d (hd : d < T), a ∈ unionF d hd := by
          intro d; induction d with
          | zero => intro _; exact h0
          | succ d ih => intro hd; exact hgap d hd (ih (by omega))
        have haT := hall (T - 1) (by omega)
        obtain ⟨f, hf, haf⟩ := (foldr_union_mem _ a).mp haT
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hf
        by_cases hkill : (H[T - 1]'(by rw [hH_len]; omega))[k].isKilledBy A
        · have hmem3 : a ∈ bucket3 := by
            refine Finset.mem_biUnion.mpr ⟨T - 1, Finset.mem_range.mpr (by omega), ?_⟩
            simp only [show T - 1 < T by omega, ↓reduceDIte]
            have haux : ∀ L : List (Fiber n),
                a ∈ L.foldr (fun f acc => (if f.isKilledBy A then A ∩ f.elems else ∅) ∪ acc) ∅ ↔
                ∃ g ∈ L, g.isKilledBy A ∧ a ∈ A ∩ g.elems := by
              intro L; induction L with
              | nil => simp
              | cons b bs ih =>
                simp only [List.foldr_cons, Finset.mem_union, ih, List.mem_cons]
                constructor
                · rintro (h1 | ⟨g, hg, hk', ha'⟩)
                  · by_cases hb : b.isKilledBy A
                    · simp only [hb, ↓reduceIte] at h1; exact ⟨b, Or.inl rfl, hb, h1⟩
                    · simp [hb] at h1
                  · exact ⟨g, Or.inr hg, hk', ha'⟩
                · rintro ⟨g, (rfl | hg), hk', ha'⟩
                  · exact Or.inl (by simp [hk', ha'])
                  · exact Or.inr ⟨g, hg, hk', ha'⟩
            exact (haux _).mpr ⟨_, List.getElem_mem hk, hkill, Finset.mem_inter.mpr ⟨haA, haf⟩⟩
          exact Finset.mem_union_left _ (Finset.mem_union_right _ hmem3)
        · have hks : k ∈ surv (T - 1) (by omega) :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, fun _ => hkill⟩
          have hmem4 : a ∈ bucket4 :=
            Finset.mem_biUnion.mpr ⟨k, hks, by simp [hk, haA, haf]⟩
          exact Finset.mem_union_right _ hmem4
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_sdiff.mpr ⟨ha_icc, h0⟩)))
  -- Bound each bucket
  have hb1 : (bucket1.card : ℝ) ≤ δ * (n : ℝ) := by
    have hcov0 := hcov (specs[0]'(by rw [hlen]; omega)) (List.getElem_mem _) n hn_ge_N0
    simpa [bucket1, unionF, hH_zero] using hcov0
  have hb2 : (bucket2.card : ℝ) ≤ ((T - 1 : ℕ) : ℝ) * (δ * (n : ℝ)) := by
    have h1 : (bucket2.card : ℝ) ≤ ∑ d ∈ Finset.range (T - 1),
        (((if hd : d + 1 < T then (unionF d (by omega)) \ (unionF (d + 1) hd) else ∅).card : ℕ) : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have hterm : ∀ d ∈ Finset.range (T - 1),
        (((if hd : d + 1 < T then (unionF d (by omega)) \ (unionF (d + 1) hd) else ∅).card : ℕ) : ℝ) ≤
          δ * (n : ℝ) := by
      intro d hd_r
      have hd : d + 1 < T := by have := Finset.mem_range.mp hd_r; omega
      simp only [hd, ↓reduceDIte]
      have hsub : (unionF d (by omega)) \ (unionF (d + 1) hd) ⊆
          (H[d]'(by rw [hH_len]; omega)).foldr
            (fun f acc => (f.elems \ unionF (d + 1) hd) ∪ acc) ∅ := by
        intro x hx
        obtain ⟨hxd, hxnd⟩ := Finset.mem_sdiff.mp hx
        obtain ⟨f, hf, hxf⟩ := (foldr_union_mem _ x).mp hxd
        have haux : ∀ L : List (Fiber n),
            x ∈ L.foldr (fun f acc => (f.elems \ unionF (d + 1) hd) ∪ acc) ∅ ↔
            ∃ g ∈ L, x ∈ g.elems \ unionF (d + 1) hd := by
          intro L; induction L with
          | nil => simp
          | cons b bs ih => simp [List.foldr_cons, Finset.mem_union, ih]
        exact (haux _).mpr ⟨f, hf, Finset.mem_sdiff.mpr ⟨hxf, hxnd⟩⟩
      have hsum_uncov : ∀ L : List (Fiber n),
          ((L.foldr (fun f acc => (f.elems \ unionF (d + 1) hd) ∪ acc) ∅).card : ℝ) ≤
          (L.map (fun f => ((f.elems \ unionF (d + 1) hd).card : ℝ))).sum := by
        intro L; induction L with
        | nil => simp
        | cons b bs ih =>
          simp only [List.foldr_cons, List.map_cons, List.sum_cons]
          have h := Finset.card_union_le (b.elems \ unionF (d + 1) hd)
            (bs.foldr (fun f acc => (f.elems \ unionF (d + 1) hd) ∪ acc) ∅)
          have hR : (((b.elems \ unionF (d + 1) hd) ∪
              bs.foldr (fun f acc => (f.elems \ unionF (d + 1) hd) ∪ acc) ∅).card : ℝ) ≤
              ((b.elems \ unionF (d + 1) hd).card : ℝ) +
              ((bs.foldr (fun f acc => (f.elems \ unionF (d + 1) hd) ∪ acc) ∅).card : ℝ) := by
            exact_mod_cast h
          linarith
      have hper_f : ∀ f ∈ H[d]'(by rw [hH_len]; omega),
          ((f.elems \ unionF (d + 1) hd).card : ℝ) ≤ δ * (f.elems.card : ℝ) := by
        intro f hf
        have hstep_eq := hH_step d hd
        change ((f.elems \ ((H[d + 1]'(by rw [hH_len]; exact hd)).foldr (fun g acc => g.elems ∪ acc) ∅)).card : ℝ) ≤ _
        rw [hstep_eq]
        exact refineFibers_uncov_card_le (hH_reg d (by omega))
          (hN_next d (by rw [hlen]; exact hd))
          (hcov _ (List.getElem_mem _)) hf
      have hlist_le : ∀ L : List (Fiber n),
          (∀ f ∈ L, ((f.elems \ unionF (d + 1) hd).card : ℝ) ≤ δ * (f.elems.card : ℝ)) →
          (L.map (fun (f : Fiber n) => ((f.elems \ unionF (d + 1) hd).card : ℝ))).sum ≤
            δ * (((L.map (fun (f : Fiber n) => f.elems.card)).sum : ℕ) : ℝ) := by
        intro L; induction L with
        | nil => intro _; simp
        | cons b bs ih =>
          intro hL
          simp only [List.map_cons, List.sum_cons, Nat.cast_add, mul_add]
          linarith [hL b List.mem_cons_self, ih fun f hf => hL f (List.mem_cons_of_mem b hf)]
      have htot_card : ((((H[d]'(by rw [hH_len]; omega)).map (fun (f : Fiber n) => f.elems.card)).sum : ℕ) : ℝ) ≤ n := by
        have h := pairwise_disjoint_subset_sum_le (H[d]'(by rw [hH_len]; omega)) (Finset.Icc 1 n)
          (hH_disj d (by omega)) fun f _ x hx => by
            have := f.elems_sub hx; simp only [Finset.mem_Icc] at this ⊢; omega
        exact_mod_cast h.trans (by simp)
      calc (((unionF d (by omega)) \ (unionF (d + 1) hd)).card : ℝ)
          ≤ (((H[d]'(by rw [hH_len]; omega)).foldr
              (fun f acc => (f.elems \ unionF (d + 1) hd) ∪ acc) ∅).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub
        _ ≤ ((H[d]'(by rw [hH_len]; omega)).map (fun f => ((f.elems \ unionF (d + 1) hd).card : ℝ))).sum :=
            hsum_uncov _
        _ ≤ δ * ((((H[d]'(by rw [hH_len]; omega)).map (fun f => f.elems.card)).sum : ℕ) : ℝ) :=
            hlist_le _ hper_f
        _ ≤ δ * (n : ℝ) := mul_le_mul_of_nonneg_left htot_card hδ.le
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    linarith
  have hb3 : (bucket3.card : ℝ) ≤ (ε / 8) * (n : ℝ) := by
    have h1 : (bucket3.card : ℝ) ≤ ∑ d ∈ Finset.range T,
        (((if hd : d < T then
          (H[d]'(by rw [hH_len]; exact hd)).foldr
            (fun (f : Fiber n) acc => (if f.isKilledBy A then A ∩ f.elems else ∅) ∪ acc) ∅
          else ∅).card : ℕ) : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have hterm : ∀ d ∈ Finset.range T,
        (((if hd : d < T then
          (H[d]'(by rw [hH_len]; exact hd)).foldr
            (fun (f : Fiber n) acc => (if f.isKilledBy A then A ∩ f.elems else ∅) ∪ acc) ∅
          else ∅).card : ℕ) : ℝ) ≤ (ε / (8 * (T : ℝ))) * (n : ℝ) := by
      intro d hd_r
      have hd : d < T := Finset.mem_range.mp hd_r
      simp only [hd, ↓reduceDIte]
      have hfold_le : ∀ L : List (Fiber n),
          (L.foldr (fun (f : Fiber n) acc => (if f.isKilledBy A then A ∩ f.elems else ∅) ∪ acc) ∅).card ≤
            L.length := by
        intro L; induction L with
        | nil => simp
        | cons b bs ih =>
          simp only [List.foldr_cons, List.length_cons]
          have h := Finset.card_union_le (if b.isKilledBy A then A ∩ b.elems else ∅)
            (bs.foldr (fun f acc => (if f.isKilledBy A then A ∩ f.elems else ∅) ∪ acc) ∅)
          have hb1 : (if b.isKilledBy A then A ∩ b.elems else ∅).card ≤ 1 := by
            split_ifs with hk
            · exact b.card_inter_le_one_of_killed hprim hk
            · simp
          omega
      have hlen_mul : ((H[d]'(by rw [hH_len]; exact hd)).length : ℝ) *
          ((specs[d]'(by rw [hlen]; exact hd)).K : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast list_length_mul_K_le _ (hH_disj d hd) (hH_reg d hd)
      have hKT := hK_T (specs[d]'(by rw [hlen]; exact hd)) (List.getElem_mem _)
      have hK_pos : (0 : ℝ) < (specs[d]'(by rw [hlen]; exact hd)).K := by
        exact_mod_cast (by have := (specs[d]'(by rw [hlen]; exact hd)).hK; omega : 0 < _)
      have hlen_bound : ((H[d]'(by rw [hH_len]; exact hd)).length : ℝ) ≤ (ε / (8 * (T : ℝ))) * (n : ℝ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        have h1' : 8 * (T : ℝ) * ((H[d]'(by rw [hH_len]; exact hd)).length : ℝ) ≤
            ε * ((H[d]'(by rw [hH_len]; exact hd)).length : ℝ) * ((specs[d]'(by rw [hlen]; exact hd)).K : ℝ) := by
          calc 8 * (T : ℝ) * ((H[d]'(by rw [hH_len]; exact hd)).length : ℝ)
              ≤ (ε * ((specs[d]'(by rw [hlen]; exact hd)).K : ℝ)) *
                  ((H[d]'(by rw [hH_len]; exact hd)).length : ℝ) :=
                mul_le_mul_of_nonneg_right hKT (by positivity)
            _ = ε * ((H[d]'(by rw [hH_len]; exact hd)).length : ℝ) *
                  ((specs[d]'(by rw [hlen]; exact hd)).K : ℝ) := by ring
        calc ((H[d]'(by rw [hH_len]; exact hd)).length : ℝ) * (8 * (T : ℝ))
            = 8 * (T : ℝ) * ((H[d]'(by rw [hH_len]; exact hd)).length : ℝ) := by ring
          _ ≤ ε * (((H[d]'(by rw [hH_len]; exact hd)).length : ℝ) *
                ((specs[d]'(by rw [hlen]; exact hd)).K : ℝ)) := by linarith
          _ ≤ ε * (n : ℝ) := mul_le_mul_of_nonneg_left hlen_mul hε.le
      exact le_trans (by exact_mod_cast hfold_le _) hlen_bound
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    have hTmul : (T : ℝ) * ((ε / (8 * (T : ℝ))) * (n : ℝ)) = (ε / 8) * (n : ℝ) := by
      field_simp [hT_posR.ne']
    linarith
  have hb4 : (bucket4.card : ℝ) ≤ (V (T - 1) (by omega) : ℝ) := by
    have h1 : bucket4.card ≤ ∑ k ∈ surv (T - 1) (by omega),
        (if hk : k < (H[T - 1]'(by rw [hH_len]; omega)).length
         then A ∩ (H[T - 1]'(by rw [hH_len]; omega))[k].elems else ∅).card :=
      Finset.card_biUnion_le
    have h2 : (∑ k ∈ surv (T - 1) (by omega),
        (if hk : k < (H[T - 1]'(by rw [hH_len]; omega)).length
         then A ∩ (H[T - 1]'(by rw [hH_len]; omega))[k].elems else ∅).card) ≤ V (T - 1) (by omega) := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hkF : k < (H[T - 1]'(by rw [hH_len]; omega)).length :=
        Finset.mem_range.mp (Finset.mem_filter.mp hk).1
      simp only [hkF, ↓reduceDIte]
      exact Fiber.isRegular_inter_le_weight (hH_reg (T - 1) (by omega) _ (List.getElem_mem hkF)) hprim
    exact_mod_cast h1.trans h2
  -- Combine all 4 buckets!
  have hA_card_le : (A.card : ℝ) ≤ (bucket1.card : ℝ) + (bucket2.card : ℝ) +
      (bucket3.card : ℝ) + (bucket4.card : ℝ) := by
    have h1 := (Finset.card_le_card hA_sub).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_union_le (bucket1 ∪ bucket2) bucket3
    have h3 := Finset.card_union_le bucket1 bucket2
    exact_mod_cast (by omega : A.card ≤ bucket1.card + bucket2.card + bucket3.card + bucket4.card)
  have hTδ : (1 + ((T - 1 : ℕ) : ℝ)) * (δ * (n : ℝ)) = (ε / 8) * (n : ℝ) := by
    have hTeq : 1 + ((T - 1 : ℕ) : ℝ) = (T : ℝ) := by
      have : 1 + (T - 1) = T := by omega
      exact_mod_cast this
    rw [hTeq]; dsimp [δ]; field_simp [hT_posR.ne']
  linarith

/-- Direct disproof of `FormalConjectures.Erdos872.erdos_872.parts.i`. -/
theorem erdos_872_parts_i_disproof :
    ¬ (∃ ε > (0 : ℝ), ∀ᶠ n in Filter.atTop, (L n : ℝ) ≥ ε * (n : ℝ)) := by
  rintro ⟨ε, hε, hge⟩
  have hlt := erdos_872_o_n ε hε
  have hbot : ∀ᶠ n : ℕ in Filter.atTop, False := by
    filter_upwards [hge, hlt] with n h1 h2
    linarith
  exact (Filter.eventually_false_iff_eq_bot.mp hbot) |> (Filter.atTop_neBot (α := ℕ)).ne

/-- Immediate corollary: proof of `FormalConjectures.Erdos872.erdos_872.parts.ii`. -/
theorem erdos_872_parts_ii :
    ¬ ∀ ε > (0 : ℝ), ∀ᶠ n in Filter.atTop, (L n : ℝ) ≥ (1 - ε) * (n : ℝ) / 2 := by
  intro hall
  have hge := hall (1 / 2) (by norm_num)
  have hlt := erdos_872_o_n (1 / 4) (by norm_num)
  have hbot : ∀ᶠ n : ℕ in Filter.atTop, False := by
    filter_upwards [hge, hlt] with n h1 h2
    linarith
  exact (Filter.eventually_false_iff_eq_bot.mp hbot) |> (Filter.atTop_neBot (α := ℕ)).ne

/-- Sanity check on the smallest nontrivial board `{2}`: `L 2 = 1`. -/
lemma L_two : L 2 = 1 := by
  have hpool : (startPos 2).pool = {2} := by
    ext x; simp [startPos]
  have hlm : legalMoves (startPos 2) = {2} := by
    ext x
    rw [mem_legalMoves, hpool]
    simp only [Finset.mem_singleton]
    constructor
    · exact fun h => h.1
    · rintro rfl
      refine ⟨rfl, ?_⟩
      simp [IsPrimitive, startPos]
  have hcard : (startPos 2).pool.card = 1 := by simp [hpool]
  unfold L gameLength
  rw [hcard]
  simp only [gameValueAux, hlm]
  simp [applyMove, startPos]

end

end Erdos872
