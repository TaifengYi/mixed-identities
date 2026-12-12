module

public import Realize
public import Patterns
public import Mathlib.Topology.Algebra.Group.Pointwise

/-!
# Uniform escape from left-precompact sets

We write all covering conditions explicitly. Pointwise multiplication
of subsets is used only for the neighbourhood and the final thickening.
-/

open Filter Topology Monoid.Coprod
open scoped Pointwise
namespace BST

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private abbrev Scale (G : Type*) [Group G] [TopologicalSpace G] :=
  {V : Set G // V ∈ 𝓝 (1 : G) ∧ V⁻¹ = V}

private def leftControl (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] : Control G G (Scale G) where
  rel i x y := x⁻¹ * y ∈ i.val
  refl i x := by
    rw [inv_mul_cancel]
    exact mem_of_mem_nhds i.property.1
  symm i x y h := by
    have h' := Set.inv_mem_inv.mpr h
    rw [i.property.2, mul_inv_rev, inv_inv] at h'
    exact h'
  act _ g x y h := by simpa [smul_eq_mul, mul_assoc] using h
  shrink i := by
    obtain ⟨W, hW, _, hs, hsub⟩ := exists_closed_nhds_one_inv_eq_mul_subset i.property.1
    refine ⟨⟨W,hW,hs⟩, fun x y z a b => ?_⟩
    simpa [mul_assoc] using hsub (Set.mul_mem_mul a b)
  meet i j := by
    obtain ⟨W, hW, _, hs, hsub⟩ :=
      exists_closed_nhds_one_inv_eq_mul_subset (inter_mem i.property.1 j.property.1)
    have sub : W ⊆ i.val ∩ j.val := by
      intro x hx
      simpa using hsub (Set.mul_mem_mul hx (mem_of_mem_nhds hW))
    exact ⟨⟨W,hW,hs⟩,fun _ _ h => (sub h).1, fun _ _ h => (sub h).2⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- The complements of all left translates of a noncovering
neighbourhood have the finite intersection property. -/
private theorem escaping {N : Set G}
    (hN : ¬ ∃ F : Finset G, ∀ x : G, ∃ f ∈ F, f⁻¹ * x ∈ N) :
    ∃ u : Ultrafilter G, ∀ a : G, ∀ᶠ y in u, a⁻¹ * y ∉ N := by
  classical
  let B := fun a : G => {x : G | a⁻¹ * x ∉ N}
  have h : ∀ T : Finset (Set G), (↑T : Set (Set G)) ⊆ Set.range B →
      (⋂₀ (↑T : Set (Set G))).Nonempty := by
    intro T hT
    have rep : ∀ t : ↥T, ∃ a : G, B a = t.val := fun t => hT t.property
    choose a ha using rep
    let F := T.attach.image a
    have he : ∃ x : G, ∀ f ∈ F, f⁻¹ * x ∉ N := by
      by_contra! bad
      exact hN ⟨F, bad⟩
    obtain ⟨x,hx⟩ := he
    refine ⟨x, Set.mem_sInter.mpr ?_⟩
    intro t ht
    rw [← (show B (a ⟨t,ht⟩) = t from ha ⟨t,ht⟩)]
    exact hx _ (Finset.mem_image_of_mem _ (Finset.mem_attach _ _))
  obtain ⟨u,hu⟩ := Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty _ h
  exact ⟨u, fun a => hu (Set.mem_range_self a)⟩

private theorem escape_pair {N W : Set G} (hW : W ∈ 𝓝 (1 : G)) (hs : W * W ⊆ N)
    {u : Ultrafilter G} (hu : ∀ a : G, ∀ᶠ y in u, a⁻¹ * y ∉ N)
    (K : Set G) (hK : ∀ V ∈ 𝓝 (1 : G), ∃ F : Finset G, ∀ k ∈ K, ∃ f ∈ F, f⁻¹ * k ∈ V)
    (c : G) : ∀ᶠ x in u, ∀ᶠ y in u, ∀ k ∈ K, (k * x)⁻¹ * (c * y) ∉ W := by
  apply Eventually.of_forall
  intro x
  have hc : Continuous (fun v : G => x⁻¹ * (v * x)) :=
    continuous_const.mul (continuous_id.mul continuous_const)
  obtain ⟨F,hF⟩ := hK _ (hc.continuousAt.preimage_mem_nhds (by simpa using hW) :
    (fun v : G => x⁻¹ * (v * x)) ⁻¹' W ∈ 𝓝 (1 : G))
  have hall : ∀ᶠ y in u, ∀ f ∈ F, (c⁻¹ * (f * x))⁻¹ * y ∉ N :=
    (eventually_all_finset F).mpr fun f _ => hu _
  apply hall.mono
  intro y hy k hk hbad
  obtain ⟨f,hf,he⟩ := hF k hk
  have hfk : (f * x)⁻¹ * (k * x) ∈ W := by
    change x⁻¹ * (f⁻¹ * k * x) ∈ W at he
    simpa [mul_assoc] using he
  apply hy f hf
  have eq := hs (Set.mul_mem_mul hfk hbad)
  rw [mul_assoc, mul_inv_cancel_left] at eq
  simpa [mul_assoc] using eq

private theorem near_transport
    (hr : ∀ V ∈ 𝓝 (1 : G), ∃ F : Finset G, ∀ a : G,
      ∃ u ∈ V, ∃ f ∈ F, ∃ v ∈ V, a = u * f * v)
    {O : Set G} (hO : O ∈ 𝓝 (1 : G)) (u : Ultrafilter G)
    (j : Scale G) (C : Finset G) {Y : Type*} [DecidableEq Y] (l a : List Y) (t : Y → Y)
    (hl : l.Nodup) (ha : a.Sublist l) (ht : (a.map t).Sublist l) :
    ∀ᶠ (p : Y → G) in draw u 1 l, ∃ h ∈ O, ∀ v ∈ a, ∀ c ∈ C,
      (c * p (t v))⁻¹ * (h * (c * p v)) ∈ j.val := by
  classical
  let J := Unit ⊕ (Fin a.length × ↥C)
  let obs (xs : List G) : J → G
    | .inl _ => 1
    | .inr (i,c) => c.val * xs.getD i.val 1
  obtain ⟨n,col,hcol⟩ := patterns hr (inter_mem hO j.property.1) J
  apply (same_colour u 1 hl ha ht (by simp) (col ∘ obs)).mono
  intro p hp
  obtain ⟨h,hh⟩ := hcol _ _ hp
  refine ⟨h, by simpa [obs] using (hh (.inl ())).1, ?_⟩
  intro v hv c hc
  obtain ⟨i,hi,hv'⟩ := List.mem_iff_getElem.mp hv
  have hi' : a[i]? = some v := List.getElem?_eq_some_iff.mpr ⟨hi,hv'⟩
  simpa only [obs, List.getD_eq_getElem?_getD, List.getElem?_map, hi', Option.map_some,
    Option.getD_some] using (hh (.inr (⟨i,hi⟩,⟨c,hc⟩))).2


/-- One neighbourhood works for all words, all arities, all open boxes
and all left-precompact sets. No metrizability or completeness is assumed. -/
public theorem uniform_escape
    (hr : ∀ V ∈ 𝓝 (1 : G), ∃ F : Finset G, ∀ a : G,
      ∃ u ∈ V, ∃ f ∈ F, ∃ v ∈ V, a = u * f * v)
    (hn : ¬ ∀ V ∈ 𝓝 (1 : G), ∃ F : Finset G, ∀ a : G, ∃ f ∈ F, f⁻¹ * a ∈ V) :
    ∃ U ∈ 𝓝 (1 : G), IsClosed U ∧ U⁻¹ = U ∧
      ∀ (r : ℕ) (w : G ∗ FreeGroup (Fin r)), snd w ≠ 1 →
      ∀ B : Fin r → Set G, (∀ i, IsOpen (B i) ∧ (B i).Nonempty) →
      ∀ K : Set G, (∀ V ∈ 𝓝 (1 : G), ∃ F : Finset G, ∀ k ∈ K, ∃ f ∈ F, f⁻¹ * k ∈ V) →
      ∃ g : Fin r → G, (∀ i, g i ∈ B i) ∧
        lift (MonoidHom.id G) (FreeGroup.lift g) w ∉
          K * {z : G | ∀ x : G, x⁻¹ * (z * x) ∈ U} := by
  classical
  obtain ⟨N,h⟩ := not_forall.mp hn
  obtain ⟨hN,hbad⟩ := not_imp.mp h
  obtain ⟨u,hu⟩ := escaping hbad
  obtain ⟨W,hW,_,_,hs⟩ := exists_closed_nhds_one_inv_eq_mul_subset hN
  obtain ⟨U,hU,hcl,hinv,hsub⟩ := exists_closed_nhds_one_inv_eq_mul_subset hW
  refine ⟨U,hU,hcl,hinv,?_⟩
  intro r w hw B hB K hK
  choose b hb using fun i => (hB i).2
  let O := {g : G | ∀ i, b i * g ∈ B i}
  have hO : O ∈ 𝓝 (1 : G) := by
    change ∀ᶠ g in 𝓝 (1 : G), ∀ i, b i * g ∈ B i
    apply eventually_all.mpr
    intro i
    have hc : Continuous (fun x : G => b i * x) := continuous_const.mul continuous_id
    exact hc.continuousAt.preimage_mem_nhds ((hB i).1.mem_nhds (by simpa using hb i))
  let z := shift b w
  have hz : snd z ≠ 1 := by rwa [show snd z = snd w from shift_snd b w]
  let R := fun x y : G => ∀ k ∈ K, (k * x)⁻¹ * (fst z * y) ∉ W
  obtain ⟨g,x,y,hg,hxy,hv⟩ := realize (leftControl G) z hz ⟨U,hU,hinv⟩ u 1 id
    (· ∈ O) (fun j C l a t hl ha ht => near_transport hr hO u j C l a t hl ha ht)
    R (escape_pair hW hs hu K hK (fst z))
  let v := lift (MonoidHom.id G) (FreeGroup.lift g) z
  change (fst z * y)⁻¹ * (v * x) ∈ U at hv
  refine ⟨fun i => b i * g i, fun i => hg i i, ?_⟩
  rw [← shift_eval]
  intro hm
  obtain ⟨k,hk,c,hc,he⟩ := Set.mem_mul.mp hm
  have hv' : (v * x)⁻¹ * (fst z * y) ∈ U := by
    have hh := Set.inv_mem_inv.mpr hv
    rw [hinv, mul_inv_rev, inv_inv] at hh
    exact hh
  have hcx : (k * x)⁻¹ * (v * x) ∈ U := by
    change k * c = v at he
    rw [← he]
    simpa [mul_assoc] using hc x
  apply hxy k hk
  simpa [mul_assoc] using hsub (Set.mul_mem_mul hcx hv')

/-- In particular, the image on each nonempty open box fails the
left-precompactness covering condition. -/
public theorem unbounded_image
    (hr : ∀ V ∈ 𝓝 (1 : G), ∃ F : Finset G, ∀ a : G,
      ∃ u ∈ V, ∃ f ∈ F, ∃ v ∈ V, a = u * f * v)
    (hn : ¬ ∀ V ∈ 𝓝 (1 : G), ∃ F : Finset G, ∀ a : G, ∃ f ∈ F, f⁻¹ * a ∈ V)
    (r : ℕ) (w : G ∗ FreeGroup (Fin r)) (hw : snd w ≠ 1)
    (B : Fin r → Set G) (hB : ∀ i, IsOpen (B i) ∧ (B i).Nonempty) :
    ¬ ∀ V ∈ 𝓝 (1 : G), ∃ F : Finset G, ∀ g : Fin r → G, (∀ i, g i ∈ B i) →
      ∃ f ∈ F, f⁻¹ * lift (MonoidHom.id G) (FreeGroup.lift g) w ∈ V := by
  intro h
  let K := {a : G | ∃ g : Fin r → G, (∀ i, g i ∈ B i) ∧
    lift (MonoidHom.id G) (FreeGroup.lift g) w = a}
  obtain ⟨U,hU,_,_,escape⟩ := uniform_escape hr hn
  have hk : ∀ V ∈ 𝓝 (1 : G), ∃ F : Finset G, ∀ k ∈ K, ∃ f ∈ F, f⁻¹ * k ∈ V := by
    intro V hV
    obtain ⟨F,hF⟩ := h V hV
    refine ⟨F,?_⟩
    rintro _ ⟨g,hg,rfl⟩
    exact hF g hg
  obtain ⟨g,hg,bad⟩ := escape r w hw B hB K hk
  apply bad
  refine Set.mem_mul.mpr ⟨_, ⟨g,hg,rfl⟩,1,?_,mul_one _⟩
  intro x
  simpa using mem_of_mem_nhds hU

end BST
