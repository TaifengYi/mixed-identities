module

public import ExtrasTopology
public import FullSp

/-!
# Density of the finitary symplectic group

Finite agreement gives density for the pointwise topology on the natural
module. This allows a result on word maps to descend to the finitary
group, even when an auxiliary action of the full group is discontinuous.
-/

namespace BST
open MixedIdentities Monoid.Coprod

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
variable (β : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2) (alt : ∀ v, β v v = 0)
  (nd : ∀ v, v ≠ 0 → ∃ w, β v w = 1)

include nd in
public theorem sp_dense :
    letI := pointwiseTopology (fullSp β) V
    DenseRange (Subgroup.inclusion (sp_le_full β alt)) := by
  let _ := pointwiseTopology (fullSp β) V
  apply dense_range_of_finite_agreement _ (hasPointwise_induced (fullSp β) V)
  intro b P
  exact sp_approx β alt nd b.val b.property P

include nd in
public theorem sp_singular_of_full {ι : Type*}
    (hs : ∀ w : fullSp β ∗ FreeGroup ι,
      (∀ b : ι → fullSp β, lift (MonoidHom.id _) (FreeGroup.lift b) w = 1) → snd w = 1)
    (w : finitarySp β alt ∗ FreeGroup ι)
    (h : ∀ b : ι → finitarySp β alt, lift (MonoidHom.id _) (FreeGroup.lift b) w = 1) :
    snd w = 1 := by
  let _ := pointwiseTopology (fullSp β) V
  let _ := (hasPointwise_induced (fullSp β) V).topologicalGroup
  let _ : FaithfulSMul (fullSp β) V :=
    ⟨fun h => Subtype.ext (LinearEquiv.ext h)⟩
  let _ := (hasPointwise_induced (fullSp β) V).t2
  exact singular_of_dense _ (sp_dense β alt nd) hs w h

include alt nd in
/-- An orbit map on the quotient of the dual which moves a point cannot
be continuous for the pointwise topology on V and a Hausdorff target. -/
public theorem dual_orbit_discontinuous [TopologicalSpace (SpQuot β)] [T2Space (SpQuot β)]
    (x : SpQuot β) (hx : ∃ g : fullSp β, g • x ≠ x) :
    letI := pointwiseTopology (fullSp β) V
    ¬ Continuous (fun g : fullSp β => g • x) := by
  let _ := pointwiseTopology (fullSp β) V
  intro hc
  have he : (fun g : fullSp β => g • x) = fun _ => x := by
    apply (sp_dense β alt nd).equalizer hc continuous_const
    exact funext fun g => finitary_trivial β alt g x
  obtain ⟨g,hg⟩ := hx
  exact hg (congrFun he g)

end BST
