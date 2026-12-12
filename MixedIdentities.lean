module

public import Solution
public import SymplecticResults
public import SpUnion
public import FreeExamples
public import ExampleGeometry
public import ExtrasTopology

/-! Main results and supplementary proofs for the manuscript.
The standalone comparison against Challenge uses the Solution module. -/

namespace BST

/-- Lemma 3 with a prescribed orientation of two endpoints. -/
public theorem oriented_walk_order {ι : Type*} (s : Finset (FreeGroup ι))
    {u v : FreeGroup ι} (hu : u ∈ s) (hv : v ∈ s) (hne : u ≠ v) :
    ∃ f : FreeGroup ι → ℚ, Set.InjOn f (↑s) ∧ f u < f v ∧
      ∀ (i : ι) (x y : FreeGroup ι), x ∈ s → y ∈ s →
        FreeGroup.of i * x ∈ s → FreeGroup.of i * y ∈ s →
        f x < f y → f (FreeGroup.of i * x) < f (FreeGroup.of i * y) := by
  obtain ⟨f,h,hi⟩ := walk_order s
  rcases lt_or_gt_of_ne (show f u ≠ f v from fun e => hne (h hu hv e)) with hlt|hgt
  · exact ⟨f,h,hlt,hi⟩
  refine ⟨fun x => -f x, fun _ hx _ hy he => h hx hy (neg_injective he),
      neg_lt_neg hgt, fun i x y hx hy hx' hy' hxy => ?_⟩
  exact neg_lt_neg (hi i y x hy hx hy' hx' (neg_lt_neg_iff.mp hxy))

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
variable (β : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2) (alt : ∀ v, β v v = 0)
  (nd : ∀ v, v ≠ 0 → ∃ w, β v w = 1)

include alt nd in
/-- Every nonzero class has a discontinuous orbit map for the pointwise
topology on the original space, for any Hausdorff topology on the quotient. -/
public theorem nonzero_discontinuous [Countable V] [Infinite V]
    [TopologicalSpace (SpQuot β)] [T2Space (SpQuot β)] (x : SpQuot β) (hx : x ≠ 0) :
    letI := MixedIdentities.pointwiseTopology (fullSp β) V
    ¬ Continuous (fun g : fullSp β => g • x) := by
  let : Infinite (SpQuot β) := dual_quotient_infinite β
  apply dual_orbit_discontinuous β alt nd
  obtain ⟨y,_,hy⟩ := Set.infinite_univ.exists_notMem_finite ((Set.finite_singleton x).insert 0)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hy
  obtain ⟨g,_,e⟩ := dual_homogeneous β alt nd ∅ Set.finite_empty x y
    (by simpa using hx) (by simpa using hy.1)
  exact ⟨g,e ▸ hy.2⟩

/-- The natural action fails higher Neumann even with a two-element set
of shifts. This applies to both the finitary and the full group. -/
public theorem natural_obstruction {H : Type*} [Group H] [MulAction H V]
    (pres : ∀ (g : H) (a b : V), β (g • a) (g • b) = β a b)
    (tv : ∀ b : V, ∃ t : H, ∀ a : V, t • a = a + β a b • b)
    (alt : ∀ v, β v v = 0) {a b : V} (hab : β a b = 1) :
    ¬ HigherNeumann H (fun s => (Submodule.span (ZMod 2) s : Set V)) := by
  intro hh
  obtain ⟨t,ht⟩ := tv b
  have hin : (Submodule.span (ZMod 2) {a} : Set V) ∩
      (Submodule.span (ZMod 2) {b} : Set V) = (Submodule.span (ZMod 2) (∅ : Set V) : Set V) := by
    ext x
    simp only [Set.mem_inter_iff, SetLike.mem_coe, Submodule.span_empty, Submodule.mem_bot]
    refine ⟨fun h => ?_, fun h => by simp [h]⟩
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp h.1
    obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp h.2
    have e := congrArg (fun y => β y b) (hr.trans hs.symm)
    simp only [map_smul, LinearMap.smul_apply, hab, alt, mul_zero, smul_eq_mul, mul_one] at e
    rw [← hr, e, zero_smul]
  obtain ⟨h,hfix,he⟩ := hh (Set.finite_singleton b) hin (Set.finite_singleton b)
    ((Set.finite_singleton t).insert 1)
  have e := pres h a b
  rw [hfix b rfl,hab] at e
  have hb : b ∈ (Submodule.span (ZMod 2) (∅ : Set V) : Set V) := by
    apply he.subset
    refine ⟨?_,Submodule.subset_span rfl⟩
    let U := Submodule.span (ZMod 2) ((fun i : H => i • (h • a)) '' {1,t})
    have h1 : h • a ∈ U := Submodule.subset_span ⟨1,by simp,one_smul _ _⟩
    have h2 : t • (h • a) ∈ U := Submodule.subset_span ⟨t,by simp,rfl⟩
    have h3 := U.add_mem h1 h2
    rw [ht,e,one_smul,sp_cancel] at h3
    exact h3
  simp only [SetLike.mem_coe,Submodule.span_empty,Submodule.mem_bot] at hb
  simp [hb] at hab

include nd in
public theorem natural_failures [Nontrivial V] :
    ¬ HigherNeumann (finitarySp β alt) (fun s => (Submodule.span (ZMod 2) s : Set V)) ∧
    ¬ HigherNeumann (fullSp β) (fun s => (Submodule.span (ZMod 2) s : Set V)) := by
  obtain ⟨a,ha⟩ := exists_ne (0 : V)
  obtain ⟨b,hab⟩ := nd a ha
  exact ⟨natural_obstruction β (sp_preserves β alt)
           (fun v => ⟨spT β alt v, spT_act β alt v⟩) alt hab,
         natural_obstruction β (fun g => g.property)
           (fun v => ⟨Subgroup.inclusion (sp_le_full β alt) (spT β alt v),fun _ => rfl⟩) alt hab⟩

open MixedIdentities.Examples Monoid.Coprod

include nd in
/-- In the natural action the algebraic closure really is the linear
span. This fact alone does not suffice for higher Neumann. -/
public theorem symplectic_acl [Infinite V] (D : Subgroup (V ≃ₗ[ZMod 2] V))
    (inc : finitarySp β alt ≤ D) {B : Set V} (hB : B.Finite) :
    acl D B = (Submodule.span (ZMod 2) B : Set V) := by
  classical
  ext a
  constructor
  · intro h
    change (fixedOrbit D B a).Finite at h
    by_contra ha
    obtain ⟨u,hu,heu⟩ := sp_separate β nd id hB.toFinset a (by
      intro J hj eq
      apply ha
      rw [eq]
      exact Submodule.sum_mem _ fun i hi =>
        Submodule.subset_span (hB.mem_toFinset.mp (hj hi)))
    simp only [id_eq] at hu
    let S := insert a B
    let : Finite S := (hB.insert a).to_subtype
    let f : V → S → ZMod 2 := fun v i => β i.val v
    obtain ⟨p,hp⟩ := Finite.exists_infinite_fiber f
    have hi : (f ⁻¹' {p}).Infinite := Set.infinite_coe_iff.mp hp
    obtain ⟨w,hw⟩ := hi.nonempty
    obtain ⟨v,hv,hn⟩ := hi.exists_notMem_finite
      (h.image (fun y => w + (u + (a + y))))
    have hz (i : V) (his : i ∈ S) : β i (w+v) = 0 := by
      have he : f w = f v := (show f w = p from hw).trans (Eq.symm hv)
      rw [map_add, show β i w = β i v from congrFun he ⟨i,his⟩, sp_twice]
    let t := Subgroup.inclusion inc (spT β alt (u + (w+v)))
    have ht (i : V) : t • i = i + β i (u+(w+v)) • (u+(w+v)) := rfl
    apply hn
    refine ⟨t • a, ⟨t,?_,rfl⟩,?_⟩
    · intro x hx
      rw [ht,map_add,hz x (Set.mem_insert_of_mem _ hx),hu x (hB.mem_toFinset.mpr hx),
        add_zero,zero_smul,add_zero]
    · dsimp only
      rw [ht,map_add,hz a (Set.mem_insert _ _),heu,add_zero,one_smul,
        sp_cancel,sp_cancel,sp_cancel]
  · intro h
    apply (Set.finite_singleton a).subset
    rintro _ ⟨g,hg,rfl⟩
    change g.val a = a
    change a ∈ Submodule.span (ZMod 2) B at h
    induction h using Submodule.span_induction with
    | mem x hx => exact hg x hx
    | zero => exact map_zero _
    | add _ _ _ _ h k => rw [map_add,h,k]
    | smul _ _ _ h => rw [map_smul,h]

include alt nd in
/-- Enlarging the acting group preserves finiteness of the tuple orbit sets. -/
public theorem full_oligomorphic (n : ℕ) :
    Finite (Quotient (MulAction.orbitRel (fullSp β) (Fin n → V))) := by
  let _ := sp_oligomorphic β alt nd n
  let Q := Quotient (MulAction.orbitRel (finitarySp β alt) (Fin n → V))
  let R := Quotient (MulAction.orbitRel (fullSp β) (Fin n → V))
  let f : Q → R := fun q => ⟦q.out⟧
  apply Finite.of_surjective f
  intro r
  refine ⟨⟦r.out⟧,?_⟩
  change (⟦(⟦r.out⟧ : Q).out⟧ : R) = r
  apply Eq.trans _ (Quotient.out_eq r)
  apply Quotient.sound
  have he := Quotient.exact (Quotient.out_eq (⟦r.out⟧ : Q))
  obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp he)
  exact MulAction.orbitRel_apply.mpr
    (MulAction.mem_orbit_iff.mpr ⟨Subgroup.inclusion (sp_le_full β alt) g,hg⟩)

include nd in
/-- The descent in Section 5 instantiated with the full group's singularity
theorem. For this premise we can use Theorem 1 independently of [MP]. -/
public theorem symplectic_descent [Infinite V] {ι : Type*} [Finite ι]
    (w : finitarySp β alt ∗ FreeGroup ι)
    (h : ∀ g : ι → finitarySp β alt, lift (MonoidHom.id _) (FreeGroup.lift g) w = 1) :
    snd w = 1 :=
  sp_singular_of_full β alt nd
    (MixedIdentities.all_mixed_identities_singular (full_oligomorphic β alt nd)) w h

end BST
