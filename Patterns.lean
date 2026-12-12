module

public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Data.Fintype.EquivFin

/-!
# Finite patterns for the diagonal action

In a Roelcke-precompact group, finite tuples have finitely many approximate
patterns up to simultaneous left translation. We use position-dependent
conjugation to keep the old coordinates close as a new one is added.
-/

open Filter Topology

namespace BST

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private theorem pattern_shrink {V : Set G} (hV : V ∈ 𝓝 (1 : G)) :
    ∃ L ∈ 𝓝 (1 : G), ∀ x ∈ L, ∀ y ∈ L, x⁻¹ * y ∈ V := by
  have h : (fun p : G × G => p.1⁻¹ * p.2) ⁻¹' V ∈ 𝓝 ((1, 1) : G × G) :=
    continuousAt_fst.inv.mul continuousAt_snd (by simpa using hV)
  rw [nhds_prod_eq, mem_prod_self_iff] at h
  obtain ⟨L, hL, sub⟩ := h
  exact ⟨L, hL, fun x hx y hy => sub (show (x, y) ∈ L ×ˢ L from ⟨hx, hy⟩)⟩

private theorem pattern_cover
    (hr : ∀ V ∈ 𝓝 (1 : G), ∃ F : Finset G, ∀ a : G,
      ∃ u ∈ V, ∃ f ∈ F, ∃ v ∈ V, a = u * f * v)
    {J : Type*} (s : Finset J) {L : Set G} (hL : L ∈ 𝓝 (1 : G)) :
    ∃ P : Finset (J → G), ∀ a : J → G, ∃ p ∈ P, ∃ t : G,
      ∀ j ∈ s, (p j)⁻¹ * (t⁻¹ * a j) ∈ L := by
  classical
  induction s using Finset.induction_on generalizing L with
  | empty =>
    refine ⟨{fun _ => 1}, fun a => ⟨fun _ => 1, by simp, 1, ?_⟩⟩
    simp
  | insert i s hi ih =>
    obtain ⟨M, hM, sub⟩ := pattern_shrink hL
    obtain ⟨P, hP⟩ := ih hM
    -- One neighbourhood works for all entries of the finitely many old patterns.
    let W := {u : G | ∀ p ∈ P, ∀ j ∈ s, (p j)⁻¹ * (u * p j) ∈ M}
    have hW : W ∈ 𝓝 (1 : G) := by
      change ∀ᶠ u in 𝓝 (1 : G), ∀ p ∈ P, ∀ j ∈ s, (p j)⁻¹ * (u * p j) ∈ M
      rw [eventually_all_finset]
      intro p _
      rw [eventually_all_finset]
      intro j _
      have hc : Continuous (fun u : G => (p j)⁻¹ * (u * p j)) :=
        continuous_const.mul (continuous_id.mul continuous_const)
      exact hc.continuousAt.preimage_mem_nhds (by simpa using hM)
    obtain ⟨F, hF⟩ := hr (W ∩ L) (inter_mem hW hL)
    refine ⟨P.biUnion (fun p => F.image (fun f => Function.update p i f)), ?_⟩
    intro a
    obtain ⟨p, hp, t, ht⟩ := hP a
    obtain ⟨u, hu, f, hf, v, hv, he⟩ := hF (t⁻¹ * a i)
    refine ⟨Function.update p i f, Finset.mem_biUnion.mpr
      ⟨p, hp, Finset.mem_image_of_mem _ hf⟩, t * u, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with hji | hjs
    · subst j
      rw [Function.update_self, mul_inv_rev, mul_assoc, he]
      simpa [mul_assoc] using hv.2
    · rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hjs))]
      have hc := sub _ (hu.1 p hp j hjs) _ (ht j hjs)
      simpa [mul_assoc] using hc

/-- Equal colours allow a single left translator bringing every coordinate
of the first tuple into the prescribed right neighbourhood of the second. -/
public theorem patterns {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (hr : ∀ V ∈ 𝓝 (1 : G), ∃ F : Finset G, ∀ a : G,
      ∃ u ∈ V, ∃ f ∈ F, ∃ v ∈ V, a = u * f * v)
    {V : Set G} (hV : V ∈ 𝓝 (1 : G)) (J : Type*) [Finite J] :
    ∃ n : ℕ, ∃ col : (J → G) → Fin n,
      ∀ a b, col a = col b → ∃ h : G, ∀ j, (b j)⁻¹ * (h * a j) ∈ V := by
  classical
  let _ := Fintype.ofFinite J
  obtain ⟨L, hL, sub⟩ := pattern_shrink hV
  obtain ⟨P, hP⟩ := pattern_cover hr (Finset.univ : Finset J) hL
  have cover (a : J → G) : ∃ p : ↥P, ∃ t : G, ∀ j, (p.val j)⁻¹ * (t⁻¹ * a j) ∈ L := by
    obtain ⟨p, hp, t, ht⟩ := hP a
    exact ⟨⟨p, hp⟩, t, fun j => ht j (Finset.mem_univ _)⟩
  choose p t ht using cover
  refine ⟨Fintype.card ↥P, fun a => Fintype.equivFin ↥P (p a), ?_⟩
  intro a b hab
  have he := (Fintype.equivFin ↥P).injective hab
  refine ⟨t b * (t a)⁻¹, ?_⟩
  intro j
  have ha := ht a j
  rw [he] at ha
  simpa [mul_assoc] using sub _ (ht b j) _ ha

end BST
