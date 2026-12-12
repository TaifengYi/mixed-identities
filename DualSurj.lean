module

public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Interpolating a finite family of functionals modulo a subspace

Given independence modulo the representable forms, one can prescribe all
the values on a vector orthogonal to finitely many specified vectors.
The proof separates one coordinate at a time.
-/

namespace MixedIdentities

open Submodule

public theorem dual_surjective {k V ι : Type*} [Field k] [AddCommGroup V]
    [Module k V] [Finite ι] (a : ι → (V →ₗ[k] k)) (R : Submodule k (V →ₗ[k] k))
    (hi : LinearIndependent k (fun i => R.mkQ (a i))) (s : Finset V)
    (β : V →ₗ[k] V →ₗ[k] k) (hβ : ∀ v, β v ∈ R) (b : ι → k) :
    ∃ v, (∀ u ∈ s, β u v = 0) ∧ ∀ i, a i v = b i := by
  classical
  let _ := Fintype.ofFinite ι
  have aux (i : ι) : ∃ v, a i v ≠ 0 ∧ (∀ j, j ≠ i → a j v = 0) ∧
      ∀ u ∈ s, β u v = 0 := by
    let L : {j : ι // j ≠ i} ⊕ ↥s → V →ₗ[k] k :=
      Sum.elim (fun j => a j.val) (fun u => β u.val)
    let Q := span k ((fun j => R.mkQ (a j)) '' {i}ᶜ)
    have hL : span k (Set.range L) ≤ Q.comap R.mkQ := by
      apply span_le.mpr
      rintro _ ⟨j,rfl⟩
      rw [SetLike.mem_coe,Submodule.mem_comap]
      cases j with
      | inl j => exact subset_span ⟨j.val,j.property,rfl⟩
      | inr u =>
        change R.mkQ (β u.val) ∈ Q
        rw [mkQ_apply,(Submodule.Quotient.mk_eq_zero R).mpr (hβ u.val)]
        exact Q.zero_mem
    by_contra h
    apply hi.notMem_span i
    apply Submodule.mem_comap.mp (hL _)
    apply mem_span_of_iInf_ker_le_ker
    intro v hv
    have hv' := (Submodule.mem_iInf _).mp hv
    by_contra h0
    exact h ⟨v,h0,fun j hj => hv' (.inl ⟨j,hj⟩),fun u hu => hv' (.inr ⟨u,hu⟩)⟩
  choose x hx ho hz using aux
  refine ⟨∑ i, (b i / a i (x i)) • x i,?_,?_⟩
  · intro u hu
    rw [map_sum]
    exact Finset.sum_eq_zero (fun j _ => by rw [map_smul,hz j u hu,smul_zero])
  · intro i
    rw [map_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ (hx i)]
    · intro j _ hj
      rw [map_smul,ho j i (Ne.symm hj),smul_zero]

end MixedIdentities
