module

public import Symplectic
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The action of the full symplectic group on the quotient of the dual

An isometry acts by precomposition with its inverse. This preserves
the subspace represented by vectors, and transvections act trivially
modulo that subspace.
-/

@[expose] public section
namespace BST

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
variable (β : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2) (alt : ∀ v, β v v = 0)

def fullSp : Subgroup (V ≃ₗ[ZMod 2] V) where
  carrier := {g | ∀ x y, β (g x) (g y) = β x y}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro g h hg hh x y
    exact (hg (h x) (h y)).trans (hh x y)
  inv_mem' := by
    intro g hg x y
    have h := hg (g.symm x) (g.symm y)
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at h
    exact h.symm

theorem sp_le_full : finitarySp β alt ≤ fullSp β :=
  fun g hg => sp_preserves β alt ⟨g,hg⟩

abbrev SpQuot := (V →ₗ[ZMod 2] ZMod 2) ⧸ LinearMap.range β

def dualPrecompose (g : fullSp β) :
    (V →ₗ[ZMod 2] ZMod 2) →ₗ[ZMod 2] (V →ₗ[ZMod 2] ZMod 2) where
  toFun f := f.comp g.1.symm.toLinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem dualPrecompose_range (g : fullSp β) :
    LinearMap.range β ≤ (LinearMap.range β).comap (dualPrecompose β g) := by
  intro f hf
  obtain ⟨v,rfl⟩ := LinearMap.mem_range.mp hf
  apply Submodule.mem_comap.mpr
  apply LinearMap.mem_range.mpr
  refine ⟨g.val v, LinearMap.ext ?_⟩
  intro x
  have h := g.property v (g.val.symm x)
  rw [LinearEquiv.apply_symm_apply] at h
  exact h

def quotientPrecompose (g : fullSp β) : SpQuot β →ₗ[ZMod 2] SpQuot β :=
  β.range.mapQ β.range (dualPrecompose β g) (dualPrecompose_range β g)

instance spQuotAction : DistribMulAction (fullSp β) (SpQuot β) where
  smul g x := quotientPrecompose β g x
  one_smul x := by
    obtain ⟨f,rfl⟩ := β.range.mkQ_surjective x
    rfl
  mul_smul _ _ x := by
    obtain ⟨f,rfl⟩ := β.range.mkQ_surjective x
    rfl
  smul_zero g := map_zero (quotientPrecompose β g)
  smul_add g x y := map_add (quotientPrecompose β g) x y

theorem dual_action (g : fullSp β) (f : V →ₗ[ZMod 2] ZMod 2) :
    g • (LinearMap.range β).mkQ f =
      (LinearMap.range β).mkQ (f.comp (g.1.symm.toLinearMap)) := rfl

/-- Finitary isometries act trivially on the dual modulo the represented
functionals. The difference for one transvection is represented by f(v)v. -/
theorem finitary_trivial (g : finitarySp β alt) (x : SpQuot β) :
    (⟨g.val, sp_le_full β alt g.property⟩ : fullSp β) • x = x := by
  let i := Subgroup.inclusion (sp_le_full β alt)
  change i g • x = x
  have hg : g ∈ Subgroup.closure (Set.range (spT β alt)) := by
    rw [spT_gen]; trivial
  induction hg using Subgroup.closure_induction with
  | mem _ h =>
    obtain ⟨v,rfl⟩ := h
    obtain ⟨f,rfl⟩ := β.range.mkQ_surjective x
    rw [dual_action, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    refine LinearMap.mem_range.mpr ⟨f v • v, LinearMap.ext ?_⟩
    intro w
    change β (f v • v) w = f (w + β w v • v) - f w
    rw [map_smul β, LinearMap.smul_apply, map_add, map_smul, add_sub_cancel_left,
      sp_symmetric β alt v w, smul_eq_mul, smul_eq_mul, mul_comm]
  | one => rw [map_one, one_smul]
  | mul _ _ _ _ ha hb => rw [map_mul, mul_smul, hb, ha]
  | inv _ _ ha => rw [map_inv, ← ha, inv_smul_smul, ha]

end BST
