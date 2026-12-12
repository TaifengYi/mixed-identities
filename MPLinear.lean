module

public import MPGeometry
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Data.Set.Finite.Lattice

/-!
# Homogeneous linear actions in characteristic two

For a linear action over the field of two elements, transitivity of every
finite pointwise stabilizer off the corresponding span implies the geometric
criterion. The finite union argument below proves the higher Neumann property
directly, without choosing a basis of the ambient space.
-/

namespace BST.MPGeometry

open Submodule

variable {G X : Type*} [Group G] [AddCommGroup X] [Module (ZMod 2) X]

private theorem binary (r : ZMod 2) : r = 0 ∨ r = 1 :=
  (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) r

private theorem finite_binary_span {A : Set X} (ha : A.Finite) :
    (↑(span (ZMod 2) A) : Set X).Finite := by
  induction A, ha using Set.Finite.induction_on with
  | empty =>
    rw [span_empty]
    exact (Set.finite_singleton (0 : X)).subset fun _ hx =>
      Set.mem_singleton_iff.mpr ((Submodule.mem_bot _).mp hx)
  | @insert x A _ _ ih =>
    refine (ih.union (ih.image (x + ·))).subset ?_
    intro y hy
    obtain ⟨r,z,hz,he⟩ := mem_span_insert.mp hy
    rcases binary r with h | h
    · rw [h, zero_smul, zero_add] at he
      exact Or.inl (he.symm ▸ hz)
    · rw [h, one_smul] at he
      exact Or.inr ⟨z,hz,he.symm⟩

private theorem finite_binary_fiber (U : Submodule (ZMod 2) X) (f : X →ₗ[ZMod 2] X)
    (hk : (↑(U ⊓ f.ker) : Set X).Finite) (c : X) :
    {x : X | x ∈ U ∧ f x = c}.Finite := by
  by_cases h : ∃ y ∈ U, f y = c
  · obtain ⟨y,hy,hfc⟩ := h
    refine (hk.image (· + y)).subset ?_
    rintro x ⟨hx,hfx⟩
    exact ⟨x-y,⟨U.sub_mem hx hy,LinearMap.mem_ker.mpr
      (by rw [map_sub,hfx,hfc,sub_self])⟩,sub_add_cancel _ _⟩
  · exact Set.finite_empty.subset fun x hx => False.elim (h ⟨x,hx⟩)

/-- For each map, either restrict to an infinite kernel, or forbid the
finitely many preimages of the finite target set inside the current space. -/
private theorem simultaneous_avoidance {F : Set (X →ₗ[ZMod 2] X)} (hf : F.Finite)
    {C : Set X} (hc : C.Finite) {B : Set X} (hb : B.Finite) (U : Submodule (ZMod 2) X)
    (hu : (↑U : Set X).Infinite) :
    ∃ x ∈ U, x ∉ B ∧ ∀ f ∈ F, f x ∈ C → f x = 0 := by
  induction F, hf using Set.Finite.induction_on generalizing B U with
  | empty =>
    obtain ⟨x,hx,hn⟩ := hu.exists_notMem_finite hb
    exact ⟨x,hx,hn,fun _ h => False.elim h⟩
  | @insert f F _ _ ih =>
    by_cases hinf : (↑(U ⊓ f.ker) : Set X).Infinite
    · obtain ⟨x,hx,hn,h⟩ := ih hb (U ⊓ f.ker) hinf
      refine ⟨x,hx.1,hn,?_⟩
      intro g hg
      rcases Set.mem_insert_iff.mp hg with rfl | hmem
      · exact fun _ => LinearMap.mem_ker.mp hx.2
      · exact h _ hmem
    · have hfin : (⋃ c ∈ C, {x : X | x ∈ U ∧ f x = c}).Finite :=
        hc.biUnion (fun c _ => finite_binary_fiber U f (Set.not_infinite.mp hinf) c)
      obtain ⟨x,hx,hn,h⟩ := ih (hb.union hfin) U hu
      refine ⟨x,hx,fun hm => hn (.inl hm),?_⟩
      intro g hg
      rcases Set.mem_insert_iff.mp hg with rfl | hmem
      · intro hm
        exact False.elim (hn (.inr (Set.mem_iUnion₂.mpr ⟨_,hm,hx,rfl⟩)))
      · exact h _ hmem

private def operator [DistribMulAction G X] (g : G) : X →ₗ[ZMod 2] X where
  toFun x := g • x
  map_add' x y := smul_add _ _ _
  map_smul' r x := by
    rcases binary r with rfl | rfl <;> simp

private theorem translated_span [DistribMulAction G X] (g : G) (A : Set X) :
    (g • ·) '' (↑(span (ZMod 2) A) : Set X) =
    (↑(span (ZMod 2) ((g • ·) '' A)) : Set X) := by
  exact congrArg (fun P : Submodule (ZMod 2) X => (P : Set X))
    (LinearMap.map_span (operator g) A)

private theorem binary_exchange {A : Set X} {x y : X}
    (hx : x ∈ span (ZMod 2) (insert y A)) (hn : x ∉ span (ZMod 2) A) :
    y ∈ span (ZMod 2) (insert x A) := by
  obtain ⟨r,z,hz,he⟩ := mem_span_insert.mp hx
  rcases binary r with h | h
  · rw [h,zero_smul,zero_add] at he
    exact False.elim (hn (he.symm ▸ hz))
  · rw [h,one_smul] at he
    refine mem_span_insert.mpr ⟨1,-z,(span (ZMod 2) A).neg_mem hz,?_⟩
    rw [one_smul,he,add_assoc,add_neg_cancel,add_zero]

private theorem binary_modular {A B C D : Set X} (hbc : B ⊆ C) (hcd : C ⊆ D)
    (h : MPIndependent (fun s => ↑(span (ZMod 2) s)) A D B) :
    MPIndependent (fun s => ↑(span (ZMod 2) s)) A D C := by
  refine Set.eq_of_subset_of_subset ?_ ?_
  · rintro x ⟨hx,hd⟩
    change x ∈ span (ZMod 2) (A ∪ C) at hx
    change x ∈ span (ZMod 2) (D ∪ C) at hd
    rw [span_union] at hx
    rw [Set.union_eq_self_of_subset_right hcd] at hd
    obtain ⟨a,ha,c,hc,rfl⟩ := mem_sup.mp hx
    have had : a ∈ span (ZMod 2) D := by
      simpa using (span (ZMod 2) D).sub_mem hd (span_mono hcd hc)
    have hab : a ∈ span (ZMod 2) B := h.subset
      ⟨span_mono Set.subset_union_left ha,span_mono Set.subset_union_left had⟩
    exact (span (ZMod 2) C).add_mem (span_mono hbc hab) hc
  · exact fun x hx => ⟨span_mono Set.subset_union_right hx,span_mono Set.subset_union_right hx⟩

private theorem binary_higher [DistribMulAction G X] [Infinite X]
    (homogeneous : ∀ B : Set X, B.Finite → ∀ x y, x ∉ span (ZMod 2) B →
      y ∉ span (ZMod 2) B → ∃ g : G, (∀ b ∈ B, g • b = b) ∧ g • x = y) :
    HigherNeumann G (fun s : Set X => ↑(span (ZMod 2) s)) := by
  intro B a hb hi C hc S hs
  have empty (x : X) (hx : x ∈ span (ZMod 2) (∅ : Set X)) : x = 0 := by
    rwa [span_empty, Submodule.mem_bot] at hx
  by_cases h0 : a = 0
  · subst a
    refine ⟨1,fun _ _ => one_smul _ _,Set.eq_of_subset_of_subset ?_ ?_⟩
    · have sub : (fun i => i • ((1 : G) • (0 : X))) '' S ⊆ ↑(span (ZMod 2) (∅ : Set X)) := by
        rintro _ ⟨i,_,rfl⟩
        simp
      exact fun _ h => Submodule.span_le.mpr sub h.1
    · exact fun _ h =>
        ⟨span_mono (Set.empty_subset _) h,span_mono (Set.empty_subset _) h⟩
  have ha : a ∉ span (ZMod 2) B :=
    fun h => h0 (empty a (hi.subset ⟨subset_span (Set.mem_singleton a),h⟩))
  let T : Set (X →ₗ[ZMod 2] X) := (operator (X := X)) '' S
  have hT := finite_binary_span (show T.Finite from hs.image _)
  obtain ⟨v,_,hv,hf⟩ := simultaneous_avoidance hT (finite_binary_span hc)
    (finite_binary_span hb) ⊤ (by rw [Submodule.top_coe]; exact Set.infinite_univ)
  obtain ⟨g,hg,hev⟩ := homogeneous B hb a v ha hv
  refine ⟨g,hg,?_⟩
  rw [hev]
  refine Set.eq_of_subset_of_subset ?_ (fun _ h =>
    ⟨span_mono (Set.empty_subset _) h,span_mono (Set.empty_subset _) h⟩)
  rintro x ⟨hx,hxc⟩
  let ev : (X →ₗ[ZMod 2] X) →ₗ[ZMod 2] X := LinearMap.applyₗ v
  have him : ev '' T = (fun i => i • v) '' S := by
    rw [show T = (operator (X := X)) '' S from rfl, Set.image_image]
    rfl
  change x ∈ span (ZMod 2) ((fun i => i • v) '' S) at hx
  rw [← him, ← LinearMap.map_span] at hx
  obtain ⟨f,hm,rfl⟩ := hx
  change f v ∈ span (ZMod 2) (∅ : Set X)
  rw [hf f hm hxc]
  exact zero_mem _

/-- The linear span geometry of a homogeneous linear action on an infinite
vector space over the field of two elements satisfies the MP hypotheses. -/
public def of_linear (G X : Type*) [Group G] [AddCommGroup X] [Module (ZMod 2) X]
    [DistribMulAction G X] [Infinite X]
    (homogeneous : ∀ B : Set X, B.Finite → ∀ x y, x ∉ span (ZMod 2) B →
      y ∉ span (ZMod 2) B → ∃ g : G, (∀ b ∈ B, g • b = b) ∧ g • x = y) :
    MPGeometry G X where
  cl A := ↑(span (ZMod 2) A)
  mono := fun _ _ h => span_mono h
  ext := fun _ => subset_span
  idem := fun _ => congrArg (fun P : Submodule (ZMod 2) X => (P : Set X)) (span_eq _)
  finite_character := by
    intro A x hx
    obtain ⟨T,hT,hy⟩ := mem_span_finite_of_mem_span hx
    exact ⟨T, T.finite_toSet, hT, hy⟩
  exchange := binary_exchange
  invariant := translated_span
  infinite := by
    intro A ha
    obtain ⟨x,_,hx⟩ := Set.infinite_univ.exists_notMem_finite (finite_binary_span ha)
    exact ⟨x,hx⟩
  modular := binary_modular
  higher := binary_higher homogeneous

end BST.MPGeometry
