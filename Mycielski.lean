module

public import Mathlib.Topology.MetricSpace.Polish

/-!
# A dense selection theorem for countably many open dense relations

At each stage a finite list of tuples of branch labels is considered.
Shrinking one finite rectangle at a time preserves the earlier conditions.
The open sets along a branch have nested closures of vanishing diameter,
so completeness supplies a point satisfying every imposed condition.
-/

open TopologicalSpace Metric Set Function Filter Topology

namespace BST
namespace Fusion

private abbrev Branch := ℕ × (ℕ → Bool)
private abbrev Patch (X : Type*) [TopologicalSpace X] :=
  {s : Set X // IsOpen s ∧ s.Nonempty}

/-- Forget every bit at positions starting at k, retaining the component number. -/
private def trunc (k : ℕ) (b : Branch) : Branch :=
  (b.1, fun m => if m < k then b.2 m else false)

private theorem trunc_step (k : ℕ) (b : Branch) :
    trunc k (trunc (k + 1) b) = trunc k b := by
  refine Prod.ext (by rfl) ?_
  funext m
  by_cases hm : m < k
  · simp [trunc, hm, Nat.le_of_lt hm]
  · simp [trunc, hm]

private theorem separated {a b : Branch} (h : a ≠ b) :
    ∀ᶠ k in atTop, trunc k a ≠ trunc k b := by
  by_cases hn : a.1 = b.1
  · have hbits : a.2 ≠ b.2 := fun e => h (Prod.ext hn e)
    obtain ⟨m, hne⟩ := Function.ne_iff.mp hbits
    filter_upwards [eventually_gt_atTop m] with k hk
    intro e
    have eq := congrArg (fun z : Branch => z.2 m) e
    exact hne (by simpa [trunc, hk] using eq)
  · refine Eventually.of_forall fun _ e => ?_
    have hf := congrArg Prod.fst e
    exact hn hf

/-- The active branches at level k have a component in Fin k
and a k-bit prefix. Only these are needed for the finite refinement. -/
private def decode (k : ℕ) (v : Fin k × (Fin k → Bool)) : Branch :=
  (v.1.val, fun m => if hm : m < k then v.2 ⟨m, hm⟩ else false)

private noncomputable def tuples (k r : ℕ) : Finset (Fin r → Branch) := by
  classical
  exact Finset.univ.image (fun v : Fin r → Fin k × (Fin k → Bool) => decode k ∘ v)

private theorem tuple_mem {k r : ℕ} (v : Fin r → Branch) (h : ∀ i, (v i).1 < k) :
    trunc k ∘ v ∈ tuples k r := by
  classical
  let w : Fin r → Fin k × (Fin k → Bool) :=
    fun i => (⟨(v i).1, h i⟩, fun m => (v i).2 m.val)
  refine Finset.mem_image.mpr ⟨w, Finset.mem_univ _, ?_⟩
  funext i
  refine Prod.ext (by rfl) ?_
  funext m
  by_cases hm : m < k <;> simp [decode, trunc, hm, w]

private theorem tuple_eventually {r : ℕ} (v : Fin r → Branch) (hv : Injective v) :
    ∀ᶠ k in atTop, trunc (k + 1) ∘ v ∈ tuples (k + 1) r ∧
      Injective (trunc (k + 1) ∘ v) := by
  have active : ∀ᶠ k in atTop, ∀ i, (v i).1 < k + 1 := by
    rw [eventually_all]
    intro i
    filter_upwards [eventually_ge_atTop (v i).1] with k hk
    exact Nat.lt_succ_of_le hk
  have apart : ∀ᶠ k in atTop, ∀ i j, i ≠ j → trunc (k + 1) (v i) ≠ trunc (k + 1) (v j) := by
    rw [eventually_all]
    intro i
    rw [eventually_all]
    intro j
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => False.elim (h hij)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (separated (hv.ne hij))
    exact eventually_atTop.mpr ⟨N, fun k hk _ => hN _ (Nat.le_succ_of_le hk)⟩
  filter_upwards [active, apart] with k hk hpair
  exact ⟨tuple_mem v hk, fun i j e => by_contra fun h => hpair i j h e⟩

section
variable {X : Type*} [MetricSpace X] {r : ℕ}

private def Satisfies (R : Set (Fin r → X)) (U : Branch → Patch X)
    (v : Fin r → Branch) : Prop :=
  ∀ x : Fin r → X, (∀ i, x i ∈ (U (v i)).val) → x ∈ R

/-- Shrink the open sets at the coordinates of one injectively labelled tuple. -/
private theorem refine_one (R : Set (Fin r → X)) (ho : IsOpen R) (hd : Dense R)
    (U : Branch → Patch X) (v : Fin r → Branch) (hv : Injective v) :
    ∃ V : Branch → Patch X, (∀ b, (V b).val ⊆ (U b).val) ∧ Satisfies R V v := by
  classical
  choose a ha using fun b => (U b).property.2
  let box := (Set.univ : Set (Fin r)).pi (fun i => (U (v i)).val)
  have hbox : IsOpen box := isOpen_set_pi finite_univ (fun i _ => (U (v i)).property.1)
  obtain ⟨x, hx, hR⟩ := hd.inter_open_nonempty box hbox ⟨a ∘ v, fun i _ => ha (v i)⟩
  obtain ⟨ε, hε, sub⟩ := Metric.isOpen_iff.mp ho x hR
  let c := Function.extend v x a
  have hc (b : Branch) : c b ∈ (U b).val := by
    by_cases h : ∃ i, v i = b
    · obtain ⟨i, rfl⟩ := h
      rw [show c (v i) = x i from hv.extend_apply x a i]
      exact hx i (Set.mem_univ _)
    · rw [show c b = a b from Function.extend_apply' x a b h]
      exact ha b
  let V : Branch → Patch X := fun b =>
    ⟨(U b).val ∩ ball (c b) ε, (U b).property.1.inter isOpen_ball,
      c b, hc b, mem_ball_self hε⟩
  refine ⟨V, fun _ _ h => h.1, ?_⟩
  intro y hy
  apply sub
  apply (dist_pi_lt_iff hε).mpr
  intro i
  have hi : dist (y i) (c (v i)) < ε := (hy i).2
  rw [show c (v i) = x i from hv.extend_apply x a i] at hi
  exact hi

private theorem refine_finite (R : Set (Fin r → X)) (ho : IsOpen R) (hd : Dense R)
    (U : Branch → Patch X) (s : Finset (Fin r → Branch)) :
    ∃ V : Branch → Patch X, (∀ b, (V b).val ⊆ (U b).val) ∧
      ∀ v ∈ s, Injective v → Satisfies R V v := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨U, fun _ => Set.Subset.rfl, by simp⟩
  | insert v s _ ih =>
    obtain ⟨W, hW, hw⟩ := ih
    by_cases hv : Injective v
    · obtain ⟨V, hV, h⟩ := refine_one R ho hd W v hv
      refine ⟨V, fun b => (hV b).trans (hW b), ?_⟩
      intro w hmem hinj
      rcases Finset.mem_insert.mp hmem with he | hs
      · exact he.symm ▸ h
      · exact fun y hy => hw w hs hinj y (fun i => hV _ (hy i))
    · refine ⟨W, hW, ?_⟩
      intro w hmem hinj
      exact hw w ((Finset.mem_insert.mp hmem).resolve_left (fun he => hv (he ▸ hinj))) hinj

/-- Subdivide to sets whose closures stay inside the previous patch. -/
private theorem small_patch (U : Patch X) (ε : ℝ) (hε : 0 < ε) :
    ∃ V : Patch X, closure V.val ⊆ U.val ∧
      ∀ x ∈ V.val, ∀ y ∈ V.val, dist x y < ε := by
  obtain ⟨z, hz⟩ := U.property.2
  obtain ⟨δ, hδ, sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (U.property.1.mem_nhds hz)
  let ρ := min δ (ε / 2)
  have hρ : 0 < ρ := lt_min hδ (half_pos hε)
  refine ⟨⟨ball z ρ, isOpen_ball, z, mem_ball_self hρ⟩, ?_, ?_⟩
  · exact closure_ball_subset_closedBall.trans
      ((closedBall_subset_closedBall (min_le_left _ _)).trans sub)
  · intro x hx y hy
    have dx : dist x z < ε / 2 := lt_of_lt_of_le (mem_ball.mp hx) (min_le_right _ _)
    have dy : dist y z < ε / 2 := lt_of_lt_of_le (mem_ball.mp hy) (min_le_right _ _)
    exact lt_of_le_of_lt (dist_triangle_right x y z)
      ((add_halves ε) ▸ add_lt_add dx dy)

/-- Every arity/relation pair is revisited arbitrarily late. -/
private def task (k : ℕ) : ℕ × ℕ := Nat.unpair (Nat.unpair k).1

private def Step (R : (r : ℕ) → ℕ → Set (Fin r → X)) (k : ℕ)
    (U V : Branch → Patch X) : Prop :=
  (∀ b, closure (V b).val ⊆ (U (trunc k b)).val) ∧
  (∀ b, ∀ x ∈ (V b).val, ∀ y ∈ (V b).val, dist x y < 1 / ((k : ℝ) + 1)) ∧
  ∀ v ∈ tuples (k + 1) (task k).1, Injective v →
    Satisfies (R (task k).1 (task k).2) V v

private theorem next_step (R : (r : ℕ) → ℕ → Set (Fin r → X))
    (hR : ∀ r n, IsOpen (R r n) ∧ Dense (R r n)) (k : ℕ) (U : Branch → Patch X) :
    ∃ V, Step R k U V := by
  have hp : 0 < 1 / ((k : ℝ) + 1) :=
    one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one)
  choose W hW hw using fun b => small_patch (U (trunc k b)) _ hp
  obtain ⟨ho, hd⟩ := hR (task k).1 (task k).2
  obtain ⟨V, hV, h⟩ := refine_finite _ ho hd W (tuples (k + 1) (task k).1)
  exact ⟨V, fun b => (closure_mono (hV b)).trans (hW b),
    fun b x hx y hy => hw b x (hV b hx) y (hV b hy), h⟩

/-- Completeness realizes the requirements along a single branch. -/
private theorem meet_branch [CompleteSpace X] (U : ℕ → Patch X)
    (nested : ∀ k, closure (U (k + 1)).val ⊆ (U k).val)
    (small : ∀ k, ∀ x ∈ (U (k + 1)).val, ∀ y ∈ (U (k + 1)).val,
      dist x y < 1 / ((k : ℝ) + 1)) :
    ∃ x, ∀ k, x ∈ (U k).val := by
  have anti : Antitone (fun k => (U k).val) :=
    antitone_nat_of_succ_le fun k => Set.Subset.trans subset_closure (nested k)
  choose u hu using fun k => (U k).property.2
  have hcu : CauchySeq u := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    exact ⟨k + 1, fun m hm n hn => lt_trans
      (small k _ (anti hm (hu m)) _ (anti hn (hu n))) hk⟩
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcu
  refine ⟨x, fun k => nested k (isClosed_closure.mem_of_tendsto hx ?_)⟩
  filter_upwards [eventually_ge_atTop (k + 1)] with n hn
  exact subset_closure (anti hn (hu n))

private theorem select [CompleteSpace X] [SecondCountableTopology X] [Nonempty X]
    (R : (r : ℕ) → ℕ → Set (Fin r → X))
    (hR : ∀ r n, IsOpen (R r n) ∧ Dense (R r n)) :
    ∃ f : Branch → X, DenseRange f ∧ ∀ r n (v : Fin r → Branch),
      Injective v → f ∘ v ∈ R r n := by
  classical
  -- Component n starts in the nth member of a countable open basis.
  obtain ⟨B, count, nonempty, basis⟩ := exists_countable_basis X
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨b, hb, -⟩ := basis.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  obtain ⟨A, hA⟩ := count.exists_eq_range ⟨b, hb⟩
  have memB (n : ℕ) : A n ∈ B := hA.symm ▸ Set.mem_range_self n
  have neA (n : ℕ) : (A n).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr (fun he => nonempty (he ▸ memB n))
  let initial : Branch → Patch X := fun a =>
    ⟨A a.1, basis.isOpen (memB a.1), neA a.1⟩
  choose next spec using next_step R hR
  let U : ℕ → Branch → Patch X := Nat.rec (motive := fun _ => Branch → Patch X) initial next
  have step (k : ℕ) : Step R k (U k) (U (k + 1)) := spec k (U k)
  -- Truncating once more recovers the parent's label.
  have realize (a : Branch) : ∃ x, ∀ k, x ∈ (U k (trunc k a)).val := by
    apply meet_branch (fun k => U k (trunc k a))
    · intro k
      have h := (step k).1 (trunc (k + 1) a)
      rw [trunc_step] at h
      exact h
    · intro k
      exact (step k).2.1 (trunc (k + 1) a)
  choose f hf using realize
  refine ⟨f, ?_, ?_⟩
  · apply dense_iff_inter_open.mpr
    rintro O ho ⟨y, hy⟩
    obtain ⟨D, hD, _, sub⟩ := basis.exists_subset_of_mem_open hy ho
    rw [hA] at hD
    obtain ⟨n, rfl⟩ := hD
    let a : Branch := (n, fun _ => false)
    exact ⟨f a, sub (hf a 0), Set.mem_range_self _⟩
  · intro r n v hv
    obtain ⟨m, hm⟩ := eventually_atTop.mp (tuple_eventually v hv)
    let k := Nat.pair (Nat.pair r n) m
    obtain ⟨hmem, hinj⟩ := hm k (Nat.right_le_pair _ _)
    have ht : task k = (r, n) := by simp [task, k]
    have h := (step k).2.2
    rw [ht] at h
    exact h _ hmem hinj (f ∘ v) (fun i => hf (v i) (k + 1))

end
end Fusion

/-- For countably many open dense relations on finite powers of a nonempty Polish
space, select a dense family indexed by countably many copies of Cantor space.
Every tuple of distinct indices satisfies all the relations of its arity.
The selected points need not be distinct unless the relations enforce it. -/
public theorem mycielski {X : Type*} [TopologicalSpace X] [PolishSpace X] [Nonempty X]
    (R : (r : ℕ) → ℕ → Set (Fin r → X))
    (hR : ∀ r n, IsOpen (R r n) ∧ Dense (R r n)) :
    ∃ f : (ℕ × (ℕ → Bool)) → X, DenseRange f ∧
      ∀ r n (v : Fin r → ℕ × (ℕ → Bool)), Function.Injective v → f ∘ v ∈ R r n := by
  let _ := upgradeIsCompletelyMetrizable X
  exact Fusion.select R hR

end BST
