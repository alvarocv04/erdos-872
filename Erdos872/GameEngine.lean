import Erdos872.Statement

/-!
# Erdős Problem 872 — Memoryless Strategy Bridge & Phase Majorization

Provides:
1. `IsShortenerPlay` — inductive specification of an alternating play following a
   memoryless Shortener strategy `σ : GamePos n → ℕ`, terminating at a maximal position.
2. `gameValueAux_le_of_strategy` / `L_le_of_strategy` — bridges the minimax definition `L n`
   to an upper bound on every terminal `σ`-play.
3. `Fiber n`, `priorityStrategy`, and `phase_majorization` — proves that for any list `F`
   of pairwise-disjoint upward-closed fibers sorted by decreasing weight, Shortener's
   priority strategy forces
     `∑ f ∈ surv, f.weight ≤ (1 + earlier.length) * maxWeight F + ∑ g ∈ playedRoots, g.weight`.
-/

namespace Erdos872

noncomputable section

/-- Replay a list of moves starting from game position `p`. -/
def playMoves {n : ℕ} : GamePos n → List ℕ → GamePos n
  | p, [] => p
  | p, x :: xs => playMoves (applyMove p x) xs

@[simp] lemma playMoves_nil {n : ℕ} (p : GamePos n) : playMoves p [] = p := rfl

@[simp] lemma playMoves_cons {n : ℕ} (p : GamePos n) (x : ℕ) (xs : List ℕ) :
    playMoves p (x :: xs) = playMoves (applyMove p x) xs := rfl

lemma playMoves_append {n : ℕ} (p : GamePos n) (xs ys : List ℕ) :
    playMoves p (xs ++ ys) = playMoves (playMoves p xs) ys := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih => simp [ih]

lemma playMoves_claimed {n : ℕ} (p : GamePos n) (xs : List ℕ) :
    (playMoves p xs).claimed = p.claimed ∪ xs.toFinset := by
  induction xs generalizing p with
  | nil => simp
  | cons x xs ih =>
    simp only [playMoves_cons, ih, applyMove, List.toFinset_cons]
    ext y
    simp

lemma playMoves_pool {n : ℕ} (p : GamePos n) (xs : List ℕ) :
    (playMoves p xs).pool = p.pool \ xs.toFinset := by
  induction xs generalizing p with
  | nil => simp
  | cons x xs ih =>
    simp only [playMoves_cons, ih, applyMove, List.toFinset_cons]
    ext y
    simp [and_left_comm, and_assoc]

/-- Alternating legal play following Shortener strategy `σ`, ending at a terminal position. -/
inductive IsShortenerPlay {n : ℕ} (σ : GamePos n → ℕ) : GamePos n → Bool → List ℕ → Prop
  | stop (p : GamePos n) (turn : Bool) (h : ¬ (legalMoves p).Nonempty) :
      IsShortenerPlay σ p turn []
  | prolong (p : GamePos n) (x : ℕ) (xs : List ℕ)
      (hx : x ∈ legalMoves p)
      (hrest : IsShortenerPlay σ (applyMove p x) false xs) :
      IsShortenerPlay σ p true (x :: xs)
  | shorten (p : GamePos n) (xs : List ℕ)
      (hne : (legalMoves p).Nonempty)
      (hrest : IsShortenerPlay σ (applyMove p (σ p)) true xs) :
      IsShortenerPlay σ p false (σ p :: xs)

/-- A Shortener strategy `σ` is valid if it always picks a legal move when one exists. -/
def IsValidStrategy {n : ℕ} (σ : GamePos n → ℕ) : Prop :=
  ∀ p : GamePos n, (legalMoves p).Nonempty → σ p ∈ legalMoves p

/-- Bridge from memoryless Shortener strategies to the minimax game value `gameValueAux`. -/
lemma gameValueAux_le_of_strategy {n : ℕ} {σ : GamePos n → ℕ} (hσ : IsValidStrategy σ)
    {B : ℕ} :
    ∀ (fuel : ℕ) (turn : Bool) (p : GamePos n),
      p.pool.card ≤ fuel →
      (∀ ms, IsShortenerPlay σ p turn ms → (playMoves p ms).claimed.card ≤ B) →
      gameValueAux fuel turn p ≤ B := by
  intro fuel
  induction fuel with
  | zero =>
    intro turn p hfuel hplay
    have hempty : ¬ (legalMoves p).Nonempty := by
      rintro ⟨x, hx⟩
      have hpos : 0 < p.pool.card := Finset.card_pos.mpr ⟨x, (mem_legalMoves.mp hx).1⟩
      omega
    simpa [gameValueAux] using hplay [] (IsShortenerPlay.stop p turn hempty)
  | succ fuel ih =>
    intro turn p hfuel hplay
    simp only [gameValueAux]
    split_ifs with hne ht
    · -- Prolonger turn: maximize over legal moves
      subst ht
      apply Finset.max'_le
      intro v hv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
      have hpool : (applyMove p x).pool.card ≤ fuel := by
        have hxpool : x ∈ p.pool := (mem_legalMoves.mp hx).1
        have hpos : 0 < p.pool.card := Finset.card_pos.mpr ⟨x, hxpool⟩
        simp only [applyMove, Finset.card_erase_of_mem hxpool]
        omega
      exact ih false (applyMove p x) hpool fun ms hms => by
        simpa [playMoves_cons] using hplay (x :: ms) (IsShortenerPlay.prolong p x ms hx hms)
    · -- Shortener turn: pick σ p
      have htf : turn = false := Bool.eq_false_iff.mpr ht
      subst htf
      have hx : σ p ∈ legalMoves p := hσ p hne
      have hmin_le : ((legalMoves p).image
          (fun x => gameValueAux fuel (!false) (applyMove p x))).min'
            (hne.image _) ≤ gameValueAux fuel true (applyMove p (σ p)) := by
        apply Finset.min'_le
        exact Finset.mem_image.mpr ⟨σ p, hx, rfl⟩
      have hpool : (applyMove p (σ p)).pool.card ≤ fuel := by
        have hxpool : σ p ∈ p.pool := (mem_legalMoves.mp hx).1
        have hpos : 0 < p.pool.card := Finset.card_pos.mpr ⟨σ p, hxpool⟩
        simp only [applyMove, Finset.card_erase_of_mem hxpool]
        omega
      have hbound : gameValueAux fuel true (applyMove p (σ p)) ≤ B :=
        ih true (applyMove p (σ p)) hpool fun ms hms => by
          simpa [playMoves_cons] using hplay (σ p :: ms) (IsShortenerPlay.shorten p ms hne hms)
      exact hmin_le.trans hbound
    · -- Terminal position
      exact hplay [] (IsShortenerPlay.stop p turn hne)

/-- Main strategy upper-bound bridge for `Erdos872.L n`. -/
theorem L_le_of_strategy {n : ℕ} {σ : GamePos n → ℕ} (hσ : IsValidStrategy σ) {B : ℕ}
    (hplay : ∀ ms, IsShortenerPlay σ (startPos n) true ms → ms.toFinset.card ≤ B) :
    L n ≤ B := by
  apply gameValueAux_le_of_strategy hσ (startPos n).pool.card true (startPos n) le_rfl
  intro ms hms
  have := hplay ms hms
  simpa [playMoves_claimed, startPos] using this

/-! ## Properties of `IsShortenerPlay` -/

lemma isShortenerPlay_nodup {n : ℕ} {σ : GamePos n → ℕ} (hσ : IsValidStrategy σ)
    {p : GamePos n} {turn : Bool} {ms : List ℕ} (h : IsShortenerPlay σ p turn ms) :
    ms.Nodup ∧ ∀ x ∈ ms, x ∈ p.pool := by
  induction h with
  | stop => exact ⟨List.nodup_nil, by simp⟩
  | prolong p x xs hx _ ih =>
    have hxpool : x ∈ p.pool := (mem_legalMoves.mp hx).1
    refine ⟨List.nodup_cons.mpr ⟨?_, ih.1⟩, ?_⟩
    · intro hmem
      have := ih.2 x hmem
      simp [applyMove] at this
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hxpool
      · have := ih.2 y hy
        simp only [applyMove, Finset.mem_erase] at this
        exact this.2
  | shorten p xs hne _ ih =>
    have hx : σ p ∈ legalMoves p := hσ p hne
    have hxpool : σ p ∈ p.pool := (mem_legalMoves.mp hx).1
    refine ⟨List.nodup_cons.mpr ⟨?_, ih.1⟩, ?_⟩
    · intro hmem
      have := ih.2 (σ p) hmem
      simp [applyMove] at this
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hxpool
      · have := ih.2 y hy
        simp only [applyMove, Finset.mem_erase] at this
        exact this.2

lemma isShortenerPlay_terminal_isPrimitive {n : ℕ} {σ : GamePos n → ℕ} (hσ : IsValidStrategy σ)
    {p : GamePos n} {turn : Bool} {ms : List ℕ}
    (hp : IsPrimitive n p.claimed) (h : IsShortenerPlay σ p turn ms) :
    IsPrimitive n (playMoves p ms).claimed := by
  induction h with
  | stop => exact hp
  | prolong p x xs hx _ ih => exact ih (mem_legalMoves.mp hx).2
  | shorten p xs hne _ ih => exact ih (mem_legalMoves.mp (hσ p hne)).2

lemma isShortenerPlay_terminal_maximal {n : ℕ} {σ : GamePos n → ℕ}
    {p : GamePos n} {turn : Bool} {ms : List ℕ} (h : IsShortenerPlay σ p turn ms) :
    ¬ (legalMoves (playMoves p ms)).Nonempty := by
  induction h with
  | stop _ _ hne => exact hne
  | prolong _ _ _ _ _ ih => exact ih
  | shorten _ _ _ _ ih => exact ih

lemma isShortenerPlay_start_isPrimitive {n : ℕ} {σ : GamePos n → ℕ} (hσ : IsValidStrategy σ)
    {ms : List ℕ} (h : IsShortenerPlay σ (startPos n) true ms) :
    IsPrimitive n ms.toFinset := by
  have hp0 : IsPrimitive n (startPos n).claimed := by
    simp [IsPrimitive, startPos]
  have := isShortenerPlay_terminal_isPrimitive hσ hp0 h
  simpa [playMoves_claimed, startPos] using this

lemma isShortenerPlay_start_maximal {n : ℕ} {σ : GamePos n → ℕ}
    {ms : List ℕ} (h : IsShortenerPlay σ (startPos n) true ms) :
    ∀ x ∈ Finset.Icc 2 n, x ∉ ms.toFinset → ¬ IsPrimitive n (insert x ms.toFinset) := by
  intro x hx hnot hprim
  have hterm := isShortenerPlay_terminal_maximal h
  apply hterm
  refine ⟨x, ?_⟩
  rw [mem_legalMoves, playMoves_pool, playMoves_claimed]
  refine ⟨?_, ?_⟩
  · simpa [startPos] using And.intro hx hnot
  · simpa [startPos] using hprim

/-- At any index `i < ms.length`, extract the legality and Shortener strategy condition. -/
lemma isShortenerPlay_step {n : ℕ} {σ : GamePos n → ℕ} (hσ : IsValidStrategy σ)
    {p : GamePos n} {turn : Bool} {ms : List ℕ}
    (h : IsShortenerPlay σ p turn ms) :
    ∀ (i : ℕ) (hi : i < ms.length),
      let pi := playMoves p (ms.take i)
      ms[i] ∈ legalMoves pi ∧
      ((turn = true ∧ i % 2 = 1) ∨ (turn = false ∧ i % 2 = 0) → ms[i] = σ pi) := by
  induction h with
  | stop => intro i hi; simp at hi
  | prolong p x xs hx hrest ih =>
    intro i hi
    cases i with
    | zero =>
      simp only [List.take_zero, playMoves_nil, List.getElem_cons_zero]
      exact ⟨hx, by intro hc; rcases hc with ⟨_, h⟩ | ⟨h, _⟩ <;> simp_all⟩
    | succ j =>
      have hj : j < xs.length := by simpa using hi
      have hstep := ih j hj
      simp only [List.take_succ_cons, playMoves_cons, List.getElem_cons_succ]
      refine ⟨hstep.1, fun hc => hstep.2 ?_⟩
      rcases hc with ⟨_, hm⟩ | ⟨hf, _⟩
      · exact Or.inr ⟨rfl, by omega⟩
      · cases hf
  | shorten p xs hne hrest ih =>
    intro i hi
    cases i with
    | zero =>
      simp only [List.take_zero, playMoves_nil, List.getElem_cons_zero]
      exact ⟨hσ p hne, fun _ => trivial⟩
    | succ j =>
      have hj : j < xs.length := by simpa using hi
      have hstep := ih j hj
      simp only [List.take_succ_cons, playMoves_cons, List.getElem_cons_succ]
      refine ⟨hstep.1, fun hc => hstep.2 ?_⟩
      rcases hc with ⟨ht, _⟩ | ⟨_, hm⟩
      · cases ht
      · exact Or.inl ⟨rfl, by omega⟩

/-! ## Upward-Closed Fibers & Priority Strategy -/

/-- A weighted upward-closed divisibility fiber inside `{2, ..., n}`. -/
structure Fiber (n : ℕ) where
  root : ℕ
  elems : Finset ℕ
  weight : ℕ
  root_mem : root ∈ elems
  elems_sub : elems ⊆ Finset.Icc 2 n
  root_dvd : ∀ x ∈ elems, root ∣ x
  upward_closed : ∀ y ∈ Finset.Icc 2 n, root ∣ y → y ∈ elems

/-- A fiber `f` is killed by terminal set `A` if some `a ∈ A` divides `f.root`. -/
def Fiber.isKilledBy {n : ℕ} (f : Fiber n) (A : Finset ℕ) : Prop :=
  ∃ a ∈ A, a ∣ f.root

/-- If `f` is killed by a primitive set `A`, then `A` contains at most one element of `f.elems`. -/
lemma Fiber.card_inter_le_one_of_killed {n : ℕ} (f : Fiber n) {A : Finset ℕ}
    (hprim : IsPrimitive n A) (hk : f.isKilledBy A) :
    (A ∩ f.elems).card ≤ 1 := by
  obtain ⟨a, haA, hadvd⟩ := hk
  refine Finset.card_le_one.mpr ?_
  intro x hx y hy
  simp only [Finset.mem_inter] at hx hy
  have hax : a ∣ x := hadvd.trans (f.root_dvd x hx.2)
  have hay : a ∣ y := hadvd.trans (f.root_dvd y hy.2)
  have hxa : x = a := by
    by_contra hne
    exact hprim.2 a haA x hx.1 (Ne.symm hne) hax
  have hya : y = a := by
    by_contra hne
    exact hprim.2 a haA y hy.1 (Ne.symm hne) hay
  rw [hxa, hya]

/-- Memoryless priority strategy for Shortener: pick the first legal element in `priority`,
otherwise pick an arbitrary legal element. -/
def priorityStrategy {n : ℕ} (priority : List ℕ) (p : GamePos n) : ℕ :=
  open scoped Classical in
  match priority.find? (fun r => decide (r ∈ legalMoves p)) with
  | some r => r
  | none =>
      if h : (legalMoves p).Nonempty then h.choose else 0

lemma priorityStrategy_valid {n : ℕ} (priority : List ℕ) :
    IsValidStrategy (priorityStrategy (n := n) priority) := by
  classical
  intro p hne
  unfold priorityStrategy
  cases hfind : priority.find? (fun r => decide (r ∈ legalMoves p)) with
  | some r =>
    have := List.find?_some hfind
    simpa using this
  | none =>
    simp [hne, hne.choose_spec]

/-- If `priority = pre ++ [r] ++ post` and `r ∈ legalMoves p`, then `priorityStrategy priority p`
returns an element of `pre ++ [r]`, and if it returns `r` then no element of `pre` is legal. -/
lemma priorityStrategy_mem_prefix {n : ℕ} {pre post : List ℕ} {r : ℕ} {p : GamePos n}
    (hr : r ∈ legalMoves p) :
    priorityStrategy (pre ++ r :: post) p ∈ pre ∨ priorityStrategy (pre ++ r :: post) p = r := by
  classical
  unfold priorityStrategy
  set pred : ℕ → Bool := fun x => decide (x ∈ legalMoves p)
  have hpred_r : pred r = true := by simp [pred, hr]
  cases hpre : pre.find? pred with
  | some x =>
    have h1 : (pre ++ r :: post).find? pred = some x := by
      rw [List.find?_append, hpre]; rfl
    rw [h1]
    exact Or.inl (List.mem_of_find?_eq_some hpre)
  | none =>
    have h1 : (pre ++ r :: post).find? pred = some r := by
      rw [List.find?_append, hpre]
      simp [hpred_r]
    rw [h1]
    exact Or.inr rfl

/-- If `r ∈ legalMoves p` and `priorityStrategy (pre ++ r :: post) p ≠ r`, then
`priorityStrategy (pre ++ r :: post) p ∈ pre`. -/
lemma priorityStrategy_ne_imp_mem_pre {n : ℕ} {pre post : List ℕ} {r : ℕ} {p : GamePos n}
    (hr : r ∈ legalMoves p) (hne : priorityStrategy (pre ++ r :: post) p ≠ r) :
    priorityStrategy (pre ++ r :: post) p ∈ pre :=
  (priorityStrategy_mem_prefix hr).resolve_right hne

/-- Auxiliary lemma: if `r ∈ Icc 2 n`, `A` is primitive with no `a ∈ A` dividing `r`, and
no element of `A` is divisible by `r`, then `r ∈ legalMoves p` when `p.claimed = A` and `r ∈ p.pool`. -/
lemma root_legal_of_prefix {n : ℕ} {f : Fiber n} {ms : List ℕ} {i : ℕ}
    (hprim : IsPrimitive n ms.toFinset)
    (hsurv : ¬ f.isKilledBy ms.toFinset)
    (hfirst : ∀ j < i, ∀ (hj : j < ms.length), ms[j] ∉ f.elems) :
    f.root ∈ legalMoves (playMoves (startPos n) (ms.take i)) := by
  rw [mem_legalMoves, playMoves_pool, playMoves_claimed]
  have hroot_icc : f.root ∈ Finset.Icc 2 n := f.elems_sub f.root_mem
  have htake_sub : (ms.take i).toFinset ⊆ ms.toFinset := by
    intro x hx
    rw [List.mem_toFinset] at hx ⊢
    exact List.mem_of_mem_take hx
  have hroot_not_take : f.root ∉ (ms.take i).toFinset := by
    intro hmem
    rw [List.mem_toFinset] at hmem
    obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hmem
    have hj_len : j < i := by
      rw [List.length_take] at hj
      exact lt_of_lt_of_le hj (min_le_left _ _)
    have hj_ms : j < ms.length := by
      rw [List.length_take] at hj
      exact lt_of_lt_of_le hj (min_le_right _ _)
    have hget : ms[j] = f.root := by
      simpa [List.getElem_take] using hjeq
    exact hfirst j hj_len hj_ms (hget ▸ f.root_mem)
  refine ⟨by simpa [startPos] using And.intro hroot_icc hroot_not_take, ?_⟩
  simp only [startPos, Finset.empty_union]
  refine ⟨?_, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hroot_icc
    · exact hprim.1 (htake_sub hx)
  · intro a ha b hb hne hab
    rcases Finset.mem_insert.mp ha with rfl | ha' <;>
    rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact hne rfl
    · -- f.root ∣ b with b ∈ ms.take i
      have hb_icc : b ∈ Finset.Icc 2 n := hprim.1 (htake_sub hb')
      have hb_mem : b ∈ f.elems := f.upward_closed b hb_icc hab
      rw [List.mem_toFinset] at hb'
      obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hb'
      have hj_len : j < i := by
        rw [List.length_take] at hj
        exact lt_of_lt_of_le hj (min_le_left _ _)
      have hj_ms : j < ms.length := by
        rw [List.length_take] at hj
        exact lt_of_lt_of_le hj (min_le_right _ _)
      have hget : ms[j] = b := by simpa [List.getElem_take] using hjeq
      exact hfirst j hj_len hj_ms (hget ▸ hb_mem)
    · -- a ∣ f.root with a ∈ ms.take i ⊆ ms
      exact hsurv ⟨a, htake_sub ha', hab⟩
    · exact hprim.2 a (htake_sub ha') b (htake_sub hb') hne hab

/-- If `f` survives a maximal primitive set `A`, then `A` intersects `f.elems`. -/
lemma Fiber.inter_nonempty_of_surv {n : ℕ} (f : Fiber n) {ms : List ℕ}
    (hprim : IsPrimitive n ms.toFinset)
    (hmax : ∀ x ∈ Finset.Icc 2 n, x ∉ ms.toFinset → ¬ IsPrimitive n (insert x ms.toFinset))
    (hsurv : ¬ f.isKilledBy ms.toFinset) :
    ∃ a ∈ ms.toFinset, a ∈ f.elems := by
  by_contra hnone
  push Not at hnone
  have hroot_icc : f.root ∈ Finset.Icc 2 n := f.elems_sub f.root_mem
  have hroot_not : f.root ∉ ms.toFinset := fun hm => hnone f.root hm f.root_mem
  apply hmax f.root hroot_icc hroot_not
  refine ⟨?_, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hroot_icc
    · exact hprim.1 hx
  · intro a ha b hb hne hab
    rcases Finset.mem_insert.mp ha with rfl | ha' <;>
    rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact hne rfl
    · exact hnone b hb' (f.upward_closed b (hprim.1 hb') hab)
    · exact hsurv ⟨a, ha', hab⟩
    · exact hprim.2 a ha' b hb' hne hab

/-- Split a list `F` at a member `f ∈ F` into `pre ++ [f] ++ post`. -/
private lemma list_split_of_mem_idx {α : Type*} (F : List α) (k : ℕ) (hk : k < F.length) :
    F = F.take k ++ F[k] :: F.drop (k + 1) := by
  have h1 := List.take_append_drop k F
  have h2 := List.drop_eq_getElem_cons hk
  rw [h2] at h1
  exact h1.symm

/-- Main weighted Phase Majorization Theorem for Shortener's priority strategy.

If Shortener uses `priorityStrategy (earlier ++ F.map (·.root) ++ later)` on a game on
`{2, ..., n}`, where `F` is a list of pairwise-disjoint upward-closed fibers sorted by
decreasing weight, and no root in `earlier` is divisible by any `f.root` (`f ∈ F`), then
for every terminal play `ms` with terminal set `A := ms.toFinset`:
  `∑ f ∈ surv(F, A), f.weight ≤ (1 + earlier.length) * W + ∑ g ∈ playedRoots(F, A), g.weight`,
where `W` is any upper bound on `f.weight` for `f ∈ F`. -/
theorem phase_majorization {n : ℕ}
    (earlier later : List ℕ) (F : List (Fiber n)) (W : ℕ)
    (hdisj : F.Pairwise (fun f g => Disjoint f.elems g.elems))
    (hsort : F.Pairwise (fun f g => g.weight ≤ f.weight))
    (hW : ∀ f ∈ F, f.weight ≤ W)
    (hearlier : ∀ r ∈ earlier, ∀ f ∈ F, ¬ (f.root ∣ r))
    {ms : List ℕ}
    (hplay : IsShortenerPlay (priorityStrategy (earlier ++ F.map (·.root) ++ later))
      (startPos n) true ms) :
    open scoped Classical in
    let A := ms.toFinset
    let surv := (Finset.range F.length).filter (fun k =>
      ∀ (hk : k < F.length), ¬ (F[k]).isKilledBy A)
    let played := (Finset.range F.length).filter (fun k =>
      ∀ (hk : k < F.length), (F[k]).root ∈ A)
    (∑ k ∈ surv, if hk : k < F.length then F[k].weight else 0) ≤
      (1 + earlier.length) * W +
      (∑ k ∈ played, if hk : k < F.length then F[k].weight else 0) := by
  classical
  set σ := priorityStrategy (n := n) (earlier ++ F.map (·.root) ++ later)
  have hσ : IsValidStrategy σ := priorityStrategy_valid _
  have hnodup : ms.Nodup := (isShortenerPlay_nodup hσ hplay).1
  have hprim : IsPrimitive n ms.toFinset := isShortenerPlay_start_isPrimitive hσ hplay
  have hmax := isShortenerPlay_start_maximal hplay
  have hstep := isShortenerPlay_step hσ hplay

  intro A surv played

  -- Helper: first index in `ms` hitting `f.elems`
  let firstHit (k : ℕ) : ℕ :=
    if h : ∃ i, ∃ (hi : i < ms.length), if hk : k < F.length then ms[i] ∈ F[k].elems else False
    then Nat.find h
    else 0

  have hfirstHit_spec : ∀ k ∈ surv,
      ∃ (hk : k < F.length) (hi : firstHit k < ms.length),
        ms[firstHit k] ∈ F[k].elems ∧
        (∀ j < firstHit k, ∀ (hj : j < ms.length), ms[j] ∉ F[k].elems) ∧
        firstHit k % 2 = 0 := by
    intro k hk_mem
    have hk_range : k < F.length := Finset.mem_range.mp (Finset.mem_filter.mp hk_mem).1
    have hsurv_k : ¬ F[k].isKilledBy A := (Finset.mem_filter.mp hk_mem).2 hk_range
    obtain ⟨a, haA, ha_in⟩ := Fiber.inter_nonempty_of_surv F[k] hprim hmax hsurv_k
    rw [List.mem_toFinset] at haA
    obtain ⟨i0, hi0, hieq⟩ := List.getElem_of_mem haA
    have hex : ∃ i, ∃ (hi : i < ms.length), if hk : k < F.length then ms[i] ∈ F[k].elems else False :=
      ⟨i0, hi0, by simp [hk_range, hieq, ha_in]⟩
    have hf_eq : firstHit k = Nat.find hex := dite_eq_left hex
    have hspec := Nat.find_spec hex
    obtain ⟨hi_n, hin_n⟩ := hspec
    have hi : firstHit k < ms.length := hf_eq ▸ hi_n
    have hin : ms[firstHit k] ∈ F[k].elems := by
      have hsub : firstHit k = Nat.find hex := hf_eq
      have hin' : ms[Nat.find hex] ∈ F[k].elems := by
        simpa [hk_range] using hin_n
      have heq_el : ms[firstHit k] = ms[Nat.find hex] := by
        congr 1
      rw [heq_el]
      exact hin'
    have hmin : ∀ j < firstHit k, ∀ (hj : j < ms.length), ms[j] ∉ F[k].elems := by
      intro j hj hj_ms hmem
      have hlt : j < Nat.find hex := hf_eq ▸ hj
      exact Nat.find_min hex hlt ⟨hj_ms, by simp [hk_range, hmem]⟩
    -- Prove firstHit k is even (Prolonger turn)
    have heven : firstHit k % 2 = 0 := by
      by_contra hodd
      have hmod1 : firstHit k % 2 = 1 := by omega
      have hlegal : F[k].root ∈ legalMoves (playMoves (startPos n) (ms.take (firstHit k))) :=
        root_legal_of_prefix hprim hsurv_k hmin
      have hsig := (hstep (firstHit k) hi).2 (Or.inl ⟨rfl, hmod1⟩)
      -- Split F.map (·.root) at k
      have hFsplit : F.map (·.root) = (F.take k).map (·.root) ++ F[k].root :: (F.drop (k + 1)).map (·.root) := by
        have hs := congrArg (List.map (·.root)) (list_split_of_mem_idx F k hk_range)
        rw [List.map_append, List.map_cons] at hs
        exact hs
      have hprio_eq : earlier ++ F.map (·.root) ++ later =
          (earlier ++ (F.take k).map (·.root)) ++ F[k].root :: ((F.drop (k + 1)).map (·.root) ++ later) := by
        rw [hFsplit]; simp [List.append_assoc]
      have hmem_root_or_pre : ms[firstHit k] ∈ earlier ++ (F.take k).map (·.root) ∨ ms[firstHit k] = F[k].root := by
        rw [hsig]
        simp only [σ, hprio_eq]
        exact priorityStrategy_mem_prefix hlegal
      rcases hmem_root_or_pre with hpre | heq_root
      · rcases List.mem_append.mp hpre with hear | htk
        · exact hearlier ms[firstHit k] hear F[k] (List.getElem_mem hk_range) (F[k].root_dvd _ hin)
        · rw [List.mem_map] at htk
          obtain ⟨g, hg_mem, hg_eq⟩ := htk
          obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hg_mem
          have hj_lt_k : j < k := by rw [List.length_take] at hj; exact lt_of_lt_of_le hj (min_le_left _ _)
          have hj_F : j < F.length := lt_trans hj_lt_k hk_range
          have hget : F[j] = g := by simpa [List.getElem_take] using hjeq
          have hdisj_jk : Disjoint F[j].elems F[k].elems :=
            List.pairwise_iff_getElem.mp hdisj j k hj_F hk_range hj_lt_k
          have hmem_j : ms[firstHit k] ∈ F[j].elems := by
            rw [← hg_eq, ← hget]; exact F[j].root_mem
          exact Finset.disjoint_left.mp hdisj_jk hmem_j hin
      · -- ms[firstHit k] = F[k].root ∈ A, contradicting hsurv_k
        apply hsurv_k
        refine ⟨F[k].root, ?_, dvd_refl _⟩
        rw [List.mem_toFinset, ← heq_root]
        exact List.getElem_mem hi
    exact ⟨hk_range, hi, hin, hmin, heven⟩

  -- Partition surv into three disjoint subsets:
  --   S0: firstHit k = 0 (card ≤ 1)
  --   S_ear: firstHit k ≥ 2 and ms[firstHit k - 1] ∈ earlier (card ≤ earlier.length)
  --   S_pl: firstHit k ≥ 2 and ms[firstHit k - 1] = F[j].root for some j < k, j ∈ played
  let S0 := surv.filter (fun k => firstHit k = 0)
  let S_ear := surv.filter (fun k => 2 ≤ firstHit k ∧
    ∃ (h : firstHit k - 1 < ms.length), ms[firstHit k - 1] ∈ earlier)
  let S_pl := surv.filter (fun k => 2 ≤ firstHit k ∧
    ¬ ∃ (h : firstHit k - 1 < ms.length), ms[firstHit k - 1] ∈ earlier)

  -- Injectivity of firstHit on surv (by pairwise disjointness of F[k].elems)
  have hfirstHit_inj : Set.InjOn firstHit surv := by
    intro k1 hk1 k2 hk2 heq
    by_contra hne
    obtain ⟨h1, hi1, hin1, _, _⟩ := hfirstHit_spec k1 hk1
    obtain ⟨h2, hi2, hin2, _, _⟩ := hfirstHit_spec k2 hk2
    have hmem2 : ms[firstHit k1] ∈ F[k2].elems := by
      simpa [heq] using hin2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Finset.disjoint_left.mp (List.pairwise_iff_getElem.mp hdisj k1 k2 h1 h2 hlt) hin1 hmem2
    · exact Finset.disjoint_left.mp (List.pairwise_iff_getElem.mp hdisj k2 k1 h2 h1 hgt) hmem2 hin1

  -- Decomposition of surv
  have hsum_split :
      (∑ k ∈ surv, if hk : k < F.length then F[k].weight else 0) =
      (∑ k ∈ S0, if hk : k < F.length then F[k].weight else 0) +
      (∑ k ∈ S_ear, if hk : k < F.length then F[k].weight else 0) +
      (∑ k ∈ S_pl, if hk : k < F.length then F[k].weight else 0) := by
    have hdisj1 : Disjoint S0 (S_ear ∪ S_pl) := by
      rw [Finset.disjoint_left]
      intro k hk0 hkrest
      have hz := (Finset.mem_filter.mp hk0).2
      rcases Finset.mem_union.mp hkrest with h1 | h2
      · have := (Finset.mem_filter.mp h1).2.1; omega
      · have := (Finset.mem_filter.mp h2).2.1; omega
    have hdisj2 : Disjoint S_ear S_pl := by
      rw [Finset.disjoint_left]
      intro k h1 h2
      exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
    have hunion : surv = S0 ∪ (S_ear ∪ S_pl) := by
      ext k
      simp only [Finset.mem_union, S0, S_ear, S_pl, Finset.mem_filter]
      constructor
      · intro hk
        obtain ⟨_, _, _, _, hev⟩ := hfirstHit_spec k hk
        by_cases h0 : firstHit k = 0
        · exact Or.inl ⟨hk, h0⟩
        · have h2 : 2 ≤ firstHit k := by omega
          by_cases he : ∃ (h : firstHit k - 1 < ms.length), ms[firstHit k - 1] ∈ earlier
          · exact Or.inr (Or.inl ⟨hk, h2, he⟩)
          · exact Or.inr (Or.inr ⟨hk, h2, he⟩)
      · rintro (⟨hk, _⟩ | ⟨hk, _⟩ | ⟨hk, _⟩) <;> exact hk
    rw [hunion, Finset.sum_union hdisj1, Finset.sum_union hdisj2, add_assoc]

  -- Bound 1: S0 has card ≤ 1, sum ≤ W
  have hS0_bound : (∑ k ∈ S0, if hk : k < F.length then F[k].weight else 0) ≤ W := by
    have hcard : S0.card ≤ 1 := Finset.card_le_one.mpr fun k1 hk1 k2 hk2 => by
      have hs1 := Finset.mem_filter.mp hk1
      have hs2 := Finset.mem_filter.mp hk2
      exact hfirstHit_inj hs1.1 hs2.1 (by rw [hs1.2, hs2.2])
    calc (∑ k ∈ S0, if hk : k < F.length then F[k].weight else 0)
        ≤ ∑ _k ∈ S0, W := Finset.sum_le_sum fun k _ => by
          split_ifs with hk
          · exact hW F[k] (List.getElem_mem hk)
          · omega
      _ = S0.card * W := by simp
      _ ≤ 1 * W := Nat.mul_le_mul_right W hcard
      _ = W := one_mul W

  -- Bound 2: S_ear has card ≤ earlier.length, sum ≤ earlier.length * W
  have hSear_bound : (∑ k ∈ S_ear, if hk : k < F.length then F[k].weight else 0) ≤ earlier.length * W := by
    have hcard : S_ear.card ≤ earlier.length := by
      -- Map k ↦ ms[firstHit k - 1] into earlier.toFinset (injective since Nodup + firstHit injective!)
      let φ : ℕ → ℕ := fun k =>
        if h : firstHit k - 1 < ms.length then ms[firstHit k - 1] else 0
      have hinj : Set.InjOn φ S_ear := by
        intro k1 hk1 k2 hk2 heq
        have s1 := Finset.mem_filter.mp hk1
        have s2 := Finset.mem_filter.mp hk2
        obtain ⟨h1, hm1⟩ := s1.2.2
        obtain ⟨h2, hm2⟩ := s2.2.2
        have hms_eq : ms[firstHit k1 - 1] = ms[firstHit k2 - 1] := by
          simpa [φ, h1, h2] using heq
        have hidx_eq : firstHit k1 - 1 = firstHit k2 - 1 :=
          (List.nodup_iff_injective_getElem.mp hnodup) (a₁ := ⟨firstHit k1 - 1, h1⟩) (a₂ := ⟨firstHit k2 - 1, h2⟩) hms_eq |> congrArg Fin.val
        have hfh_eq : firstHit k1 = firstHit k2 := by
          have := s1.2.1; have := s2.2.1; omega
        exact hfirstHit_inj s1.1 s2.1 hfh_eq
      have hsub : S_ear.image φ ⊆ earlier.toFinset := by
        intro x hx
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨h1, hm1⟩ := (Finset.mem_filter.mp hk).2.2
        simpa [φ, h1, List.mem_toFinset] using hm1
      calc S_ear.card = (S_ear.image φ).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ earlier.toFinset.card := Finset.card_le_card hsub
        _ ≤ earlier.length := List.toFinset_card_le earlier
    calc (∑ k ∈ S_ear, if hk : k < F.length then F[k].weight else 0)
        ≤ ∑ _k ∈ S_ear, W := Finset.sum_le_sum fun k _ => by
          split_ifs with hk
          · exact hW F[k] (List.getElem_mem hk)
          · omega
      _ = S_ear.card * W := by simp
      _ ≤ earlier.length * W := Nat.mul_le_mul_right W hcard

  -- Bound 3: S_pl injects into played with weight ≤ image weight!
  have hSpl_bound :
      (∑ k ∈ S_pl, if hk : k < F.length then F[k].weight else 0) ≤
      (∑ k ∈ played, if hk : k < F.length then F[k].weight else 0) := by
    have hmap : ∀ k ∈ S_pl, ∃ j ∈ played,
        (∃ (hj : j < F.length) (hs : firstHit k - 1 < ms.length),
          ms[firstHit k - 1] = F[j].root ∧
          (if hk : k < F.length then F[k].weight else 0) ≤ F[j].weight) := by
      intro k hk_pl
      have hsp := Finset.mem_filter.mp hk_pl
      obtain ⟨hk_F, hi_k, _, hmin_k, hev_k⟩ := hfirstHit_spec k hsp.1
      have h2 : 2 ≤ firstHit k := hsp.2.1
      have hnot_ear := hsp.2.2
      let s := firstHit k - 1
      have hs_lt : s < ms.length := by omega
      have hs_odd : s % 2 = 1 := by omega
      have hs_min : ∀ j < s, ∀ (hj : j < ms.length), ms[j] ∉ F[k].elems :=
        fun j hj hj_ms => hmin_k j (by omega) hj_ms
      have hsurv_k : ¬ F[k].isKilledBy A := (Finset.mem_filter.mp hsp.1).2 hk_F
      have hlegal_s : F[k].root ∈ legalMoves (playMoves (startPos n) (ms.take s)) :=
        root_legal_of_prefix hprim hsurv_k hs_min
      have hsig_s := (hstep s hs_lt).2 (Or.inl ⟨rfl, hs_odd⟩)
      have hFsplit : F.map (·.root) = (F.take k).map (·.root) ++ F[k].root :: (F.drop (k + 1)).map (·.root) := by
        have hs := congrArg (List.map (·.root)) (list_split_of_mem_idx F k hk_F)
        rw [List.map_append, List.map_cons] at hs
        exact hs
      have hprio_eq : earlier ++ F.map (·.root) ++ later =
          (earlier ++ (F.take k).map (·.root)) ++ F[k].root :: ((F.drop (k + 1)).map (·.root) ++ later) := by
        rw [hFsplit]; simp [List.append_assoc]
      have hmem_or_eq : ms[s] ∈ earlier ++ (F.take k).map (·.root) ∨ ms[s] = F[k].root := by
        rw [hsig_s]
        simp only [σ, hprio_eq]
        exact priorityStrategy_mem_prefix hlegal_s
      have hne_root : ms[s] ≠ F[k].root := by
        intro heq
        apply hsurv_k
        exact ⟨F[k].root, List.mem_toFinset.mpr (heq ▸ List.getElem_mem hs_lt), dvd_refl _⟩
      have hmem_pre : ms[s] ∈ earlier ++ (F.take k).map (·.root) := hmem_or_eq.resolve_right hne_root
      have hmem_take : ms[s] ∈ (F.take k).map (·.root) := by
        rcases List.mem_append.mp hmem_pre with hear | htk
        · exact absurd ⟨hs_lt, hear⟩ hnot_ear
        · exact htk
      rw [List.mem_map] at hmem_take
      obtain ⟨g, hg_mem, hg_eq⟩ := hmem_take
      obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hg_mem
      have hj_lt_k : j < k := by rw [List.length_take] at hj; exact lt_of_lt_of_le hj (min_le_left _ _)
      have hj_F : j < F.length := lt_trans hj_lt_k hk_F
      have hget : F[j] = g := by simpa [List.getElem_take] using hjeq
      have hroot_eq : ms[s] = F[j].root := by rw [← hg_eq, ← hget]
      have hj_played : j ∈ played := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_F, fun _ => ?_⟩
        rw [List.mem_toFinset, ← hroot_eq]
        exact List.getElem_mem hs_lt
      have hwt_le : F[k].weight ≤ F[j].weight :=
        List.pairwise_iff_getElem.mp hsort j k hj_F hk_F hj_lt_k
      exact ⟨j, hj_played, hj_F, hs_lt, hroot_eq, by simp [hk_F, hwt_le]⟩
    -- Build injection ψ : S_pl → played via Classical.choose
    let ψ : ℕ → ℕ := fun k =>
      if h : k ∈ S_pl then (hmap k h).choose else 0
    have hψ_mem : ∀ k ∈ S_pl, ψ k ∈ played := fun k hk => by
      simp only [ψ, hk, ↓reduceDIte]
      exact (hmap k hk).choose_spec.1
    have hψ_le : ∀ k ∈ S_pl,
        (if hk : k < F.length then F[k].weight else 0) ≤
        (if hj : ψ k < F.length then F[ψ k].weight else 0) := fun k hk => by
      have hspec := (hmap k hk).choose_spec.2
      obtain ⟨hj_F, _, _, hle⟩ := hspec
      simp only [ψ, hk, ↓reduceDIte, hj_F]
      exact hle
    have hψ_inj : Set.InjOn ψ S_pl := by
      intro k1 hk1 k2 hk2 heq
      have hk1' : k1 ∈ S_pl := hk1
      have hk2' : k2 ∈ S_pl := hk2
      have s1 := (hmap k1 hk1').choose_spec.2
      have s2 := (hmap k2 hk2').choose_spec.2
      obtain ⟨hj1, hs1, hroot1, _⟩ := s1
      obtain ⟨hj2, hs2, hroot2, _⟩ := s2
      have hψeq : (hmap k1 hk1').choose = (hmap k2 hk2').choose := by
        simpa [ψ, hk1', hk2'] using heq
      have hms_eq : ms[firstHit k1 - 1] = ms[firstHit k2 - 1] := by
        rw [hroot1, hroot2]
        have : F[(hmap k1 hk1').choose] = F[(hmap k2 hk2').choose] := by
          congr 1
        rw [this]
      have hidx_eq : firstHit k1 - 1 = firstHit k2 - 1 :=
        (List.nodup_iff_injective_getElem.mp hnodup) (a₁ := ⟨firstHit k1 - 1, hs1⟩) (a₂ := ⟨firstHit k2 - 1, hs2⟩) hms_eq |> congrArg Fin.val
      have hfh_eq : firstHit k1 = firstHit k2 := by
        have := (Finset.mem_filter.mp hk1').2.1
        have := (Finset.mem_filter.mp hk2').2.1
        omega
      exact hfirstHit_inj (Finset.mem_filter.mp hk1').1 (Finset.mem_filter.mp hk2').1 hfh_eq
    calc (∑ k ∈ S_pl, if hk : k < F.length then F[k].weight else 0)
        ≤ ∑ k ∈ S_pl, if hj : ψ k < F.length then F[ψ k].weight else 0 :=
          Finset.sum_le_sum hψ_le
      _ = ∑ j ∈ S_pl.image ψ, if hj : j < F.length then F[j].weight else 0 :=
          (Finset.sum_image (f := fun j => if hj : j < F.length then F[j].weight else 0)
            (fun a ha b hb hab => hψ_inj ha hb hab)).symm
      _ ≤ ∑ j ∈ played, if hj : j < F.length then F[j].weight else 0 := by
          apply Finset.sum_le_sum_of_subset
          intro j hj
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
          exact hψ_mem k hk

  rw [hsum_split]
  have h1 : (1 + earlier.length) * W = W + earlier.length * W := by ring
  omega

end

end Erdos872
