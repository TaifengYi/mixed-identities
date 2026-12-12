module

public import DualSurj
public import DualInfinite
public import FullSp
public import MPLinear
public import BackForth

/-!
# The full symplectic group admits the Marimon–Pinsker geometry

Use the action on the linear dual modulo the image of the given symplectic
form. Independent classes lift to independent systems of linear conditions,
even after requiring orthogonality to finitely many vectors. A back-and-forth
isometry matches any two such systems, giving homogeneity.
-/

namespace BST
open Submodule

local notation "k" => ZMod 2
variable {V : Type*} [AddCommGroup V] [Module k V]
variable (β : V →ₗ[k] V →ₗ[k] k) (alt : ∀ v, β v v = 0)
  (nd : ∀ v, v ≠ 0 → ∃ w, β v w = 1)

include alt in
private theorem dual_lifts {ι : Type*} [Finite ι] (a : ι → SpQuot β)
    (ha : LinearIndependent k a) :
    ∃ P : V →ₗ[k] (ι → k),
      (∀ i, β.range.mkQ ((LinearMap.proj i).comp P) = a i) ∧
      ∀ s : Finset V, ∀ b : ι → k, ∃ v, (∀ u ∈ s, β v u = 0) ∧ P v = b := by
  classical
  choose f hf using fun i => β.range.mkQ_surjective (a i)
  have hi : LinearIndependent k (fun i => β.range.mkQ (f i)) := by
    simpa only [hf] using ha
  refine ⟨LinearMap.pi f, hf, ?_⟩
  intro s b
  obtain ⟨v,hv,hf'⟩ := MixedIdentities.dual_surjective f β.range hi s β
    (fun v => LinearMap.mem_range_self _ _) b
  refine ⟨v,?_,funext hf'⟩
  intro u hu
  have h := alt (v+u)
  simpa only [map_add, LinearMap.add_apply, alt, hv u hu, add_zero, zero_add] using h

include alt nd in
/-- Any two independent finite families in the quotient dual are conjugate. -/
public theorem dual_match [Countable V] {ι : Type*} [Finite ι]
    {a b : ι → SpQuot β} (ha : LinearIndependent k a) (hb : LinearIndependent k b) :
    ∃ g : fullSp β, ∀ i, g • a i = b i := by
  obtain ⟨P,hP,hp⟩ := dual_lifts β alt a ha
  obtain ⟨Q,hQ,hq⟩ := dual_lifts β alt b hb
  obtain ⟨g,hg,he⟩ := sp_back_forth β alt nd P Q hp hq
  refine ⟨⟨g,hg⟩,fun i => ?_⟩
  rw [← hP i,← hQ i, dual_action]
  apply congrArg β.range.mkQ
  apply LinearMap.ext
  intro v
  change P (g.symm v) i = Q v i
  rw [← he,LinearEquiv.apply_symm_apply]

include alt nd in
/-- Homogeneity in the sense of [MP, Fact 4.2(2)]. -/
public theorem dual_homogeneous [Countable V] (B : Set (SpQuot β)) (hB : B.Finite)
    (x y : SpQuot β) (hx : x ∉ span k B) (hy : y ∉ span k B) :
    ∃ g : fullSp β, (∀ b ∈ B, g • b = b) ∧ g • x = y := by
  classical
  obtain ⟨s,hs,he,hi⟩ := exists_linearIndependent k B
  let : Finite s := hB.subset hs
  have e : Set.range (@Subtype.val _ (· ∈ s)) = s := Subtype.range_coe
  rw [← he,← e] at hx hy
  obtain ⟨g,hg⟩ := dual_match β alt nd (hi.option hx) (hi.option hy)
  refine ⟨g,?_,hg none⟩
  intro b hb
  have mem : b ∈ span k s := he.symm ▸ (show b ∈ span k B from subset_span hb)
  clear hb
  change quotientPrecompose β g b = b
  induction mem using Submodule.span_induction with
  | mem u hu => exact hg (some ⟨u,hu⟩)
  | zero => exact map_zero _
  | add _ _ _ _ ih ih' => rw [map_add, ih, ih']
  | smul _ _ _ ih => rw [map_smul, ih]

/-- In contrast to the finitary group, the full group has an action
with an infinite-dimensional higher Neumann modular pregeometry. -/
public noncomputable def fullSpGeometry [Countable V] [Infinite V]
    (alt : ∀ v, β v v = 0) (nd : ∀ v, v ≠ 0 → ∃ w, β v w = 1) :
    MPGeometry (fullSp β) (SpQuot β) :=
  letI : Infinite (SpQuot β) := dual_quotient_infinite β
  MPGeometry.of_linear _ _ (dual_homogeneous β alt nd)

end BST
