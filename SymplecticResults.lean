module

public import Obstruction
public import DualAction
public import SpSimple
public import SpDensity
public import PlaneSpace

/-!
# The finitary group and its closure

All actions in the negative result are arbitrary actions of abstract groups.
In particular no topology or cardinality restriction on the new set is used.
The final theorem takes the actual countable orthogonal sum of planes.
-/

namespace BST

section Abstract
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

/-- The odd-relation claim from Step 1, allowing repetitions in the list. -/
public theorem no_odd_relation {G X : Type*} [Group G] [MulAction G V] [MulAction G X]
    (D : TransvectionData G V) (M : SimpleMP G X) (hi : ∀ u, (D.t u)⁻¹ = D.t u)
    (x : X) (us : List V) (hm : ∀ u ∈ us, D.t u • x ≠ x)
    (ho : Odd us.length) : us.sum ≠ 0 := by
  obtain ⟨w,hw⟩ := D.finite_witness M hi x us.finite_toSet hm
  have e : us.map (D.β.flip w) = us.map (fun _ => (1 : ZMod 2)) :=
    List.map_congr_left (fun u hu => hw _ hu)
  intro hz
  obtain ⟨j,hj⟩ := ho.exists_bit1
  have q := congrArg (D.β.flip w) hz
  rw [map_list_sum,e,List.map_const',List.sum_replicate,hj,add_smul,
    Nat.mul_comm 2 j,mul_smul,two_smul,show (1 : ZMod 2)+1=0 by decide,
    smul_zero,one_smul,zero_add,map_zero] at q
  exact (by decide : (1 : ZMod 2) ≠ 0) q

variable (β : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2) (alt : ∀ v, β v v = 0)
  (nd : ∀ v, v ≠ 0 → ∃ w, β v w = 1)

include nd in
/-- Proposition 8, arbitrary action on an arbitrary universe of points. -/
public theorem finitary_no_geometry [Infinite V] (X : Type*) [MulAction (finitarySp β alt) X] :
    ¬ Nonempty (MPGeometry (finitarySp β alt) X) := by
  rintro ⟨m⟩
  exact (symplecticData β alt nd).obstruction m.simplify (spT_inverse β alt)

include nd in
/-- In each infinite action there is a point algebraic over some finite set
which does not contain it. -/
public theorem finitary_algebraicity [Infinite V] (X : Type*) [Infinite X]
    [MulAction (finitarySp β alt) X] :
    ∃ B : Set X, B.Finite ∧ ∃ a : X, a ∉ B ∧
      {y : X | ∃ g : finitarySp β alt, (∀ b ∈ B, g • b = b) ∧ g • a = y}.Finite := by
  by_contra h
  refine finitary_no_geometry β alt nd X ⟨MPGeometry.of_no_algebraicity _ _ ?_⟩
  intro B a hb ha hf
  exact h ⟨B,hb,a,ha,hf⟩

include alt nd in
/-- Proposition 9. The action on the quotient of the algebraic dual
satisfies the geometric criterion, with linear span as closure. -/
public theorem full_geometry [Infinite V] [Countable V] :
    Nonempty (MPGeometry (fullSp β) (SpQuot β)) :=
  ⟨fullSpGeometry β alt nd⟩

end Abstract

namespace PlaneSpace

universe u
/-- Both groups on the concrete countable direct sum over the two-element field. -/
public theorem symplectic_comparison :
    IsSimpleGroup (finitarySp β alt) ∧
    (∀ n : ℕ, Finite (Quotient (MulAction.orbitRel (finitarySp β alt) (Fin n → V)))) ∧
    (∀ (X : Type u) (_ : MulAction (finitarySp β alt) X),
      ¬ Nonempty (MPGeometry (finitarySp β alt) X)) ∧
    (letI := MixedIdentities.pointwiseTopology (fullSp β) V
     DenseRange (Subgroup.inclusion (sp_le_full β alt))) ∧
    Nonempty (MPGeometry (fullSp β) (SpQuot β)) ∧
    (∀ (g : finitarySp β alt) (x : SpQuot β), Subgroup.inclusion (sp_le_full β alt) g • x = x) :=
  ⟨finitarySp_simple β alt nd, sp_oligomorphic β alt nd,
   fun X _ => finitary_no_geometry β alt nd X, sp_dense β alt nd,
   ⟨fullSpGeometry β alt nd⟩, finitary_trivial β alt⟩

end PlaneSpace
end BST
