module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# The quotient of the algebraic dual by represented forms

An infinite vector space over the field of two elements has an uncountable
algebraic dual. The argument diagonalizes on a sequence of basis vectors.
If the space itself is countable, quotienting the dual by the range of
a bilinear form still leaves an uncountable space.
-/

namespace BST

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Infinite V]

public theorem dual_uncountable : Uncountable (V →ₗ[ZMod 2] ZMod 2) := by
  apply (uncountable_iff_not_countable _).mpr
  intro hc
  obtain ⟨ι,⟨b⟩⟩ := Module.Basis.exists_basis (ZMod 2) V
  have hi : Infinite ι := by
    constructor
    intro hf
    exact (Infinite.not_finite (α := V)) (Finite.of_surjective _ b.equivFun.symm.surjective)
  let e := Infinite.natEmbedding ι
  obtain ⟨f,hf⟩ := exists_surjective_nat (V →ₗ[ZMod 2] ZMod 2)
  let d : ℕ → ZMod 2 := fun n => f n (b (e n)) + 1
  let c : ι → ZMod 2 := Function.extend e d (fun _ => 0)
  obtain ⟨n,hn⟩ := hf (b.constr (ZMod 2) c)
  have he : f n (b (e n)) = f n (b (e n)) + 1 := calc
    _ = (b.constr (ZMod 2) c) (b (e n)) := by rw [hn]
    _ = c (e n) := b.constr_basis (ZMod 2) c (e n)
    _ = _ := e.injective.extend_apply d _ n
  exact one_ne_zero (add_left_cancel (he.symm.trans (add_zero _).symm))

public theorem dual_quotient_uncountable [Countable V]
    (β : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2) :
    Uncountable ((V →ₗ[ZMod 2] ZMod 2) ⧸ LinearMap.range β) := by
  apply (uncountable_iff_not_countable _).mpr
  intro hc
  let W := V →ₗ[ZMod 2] ZMod 2
  let P := LinearMap.range β
  choose r hr using P.mkQ_surjective
  let F : (W ⧸ P) × V → W := fun p => β p.2 + r p.1
  have hs : Function.Surjective F := by
    intro z
    have hz : z - r (P.mkQ z) ∈ P := (Submodule.Quotient.eq P).mp (hr (P.mkQ z)).symm
    obtain ⟨x,hx⟩ := LinearMap.mem_range.mp hz
    exact ⟨(P.mkQ z,x),show β x + r (P.mkQ z) = z by rw [hx, sub_add_cancel]⟩
  have hu : Uncountable W := dual_uncountable
  exact not_countable hs.countable

public theorem dual_quotient_infinite [Countable V]
    (β : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2) :
    Infinite ((V →ₗ[ZMod 2] ZMod 2) ⧸ LinearMap.range β) := by
  have hu := dual_quotient_uncountable β
  exact ⟨fun h => (uncountable_iff_not_countable _).mp hu (by infer_instance)⟩

end BST
