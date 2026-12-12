module

public import Oligomorphic
public import Relative
public import Examples

/-!
# Pointwise topology, density and examples

The topology on a group with a permutation action is characterized by finite
agreement, allowing arbitrary sets and actions with a kernel. The Baire
category argument uses one open dense condition for each finite exclusion.
-/

namespace MixedIdentities

open Topology Filter Monoid.Coprod
open scoped Pointwise

variable {G H Ω ι : Type*} [Group G] [Group H]

/-- Evaluation is continuous, even when the constants are mapped in from
an abstract group with no topology. -/
public theorem continuous_evaluation [TopologicalSpace H] [IsTopologicalGroup H]
    (φ : G →* H) (w : G ∗ FreeGroup ι) :
    Continuous (fun h : ι → H => lift φ (FreeGroup.lift h) w) := by
  induction w using Monoid.Coprod.induction_on with
  | inl a => simp only [lift_apply_inl]; exact continuous_const
  | inr b =>
    simp only [lift_apply_inr]
    induction b using FreeGroup.induction_on with
    | one => simp only [map_one]; exact continuous_const
    | of j => simp only [FreeGroup.lift_apply_of]; exact continuous_apply j
    | inv_of _ h => simp only [map_inv]; exact h.inv
    | mul _ _ h k => simp only [map_mul]; exact h.mul k
  | mul _ _ h k => simp only [map_mul]; exact h.mul k

/-- For a homomorphism with dense range, identities extend to the whole
target upon applying the homomorphism to the constants. -/
public theorem identity_on_dense_range [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    (φ : G →* H) (hd : DenseRange φ) (w : G ∗ FreeGroup ι)
    (hw : ∀ g : ι → G, lift (MonoidHom.id G) (FreeGroup.lift g) w = 1) :
    ∀ b : ι → H, lift φ (FreeGroup.lift b) w = 1 := by
  have hp : DenseRange (fun g : ι → G => φ ∘ g) :=
    DenseRange.piMap (X := fun _ : ι => G) (Y := fun _ => H) (f := fun _ => φ) (fun _ => hd)
  have hf : (fun b : ι → H => lift φ (FreeGroup.lift b) w) = fun _ => 1 := by
    apply hp.equalizer (continuous_evaluation φ w) continuous_const
    funext g
    have he : lift φ (FreeGroup.lift (φ ∘ g)) =
        φ.comp (lift (MonoidHom.id G) (FreeGroup.lift g)) := by
      apply Monoid.Coprod.hom_ext
      · apply MonoidHom.ext; intro a; simp
      · apply FreeGroup.ext_hom; intro i; simp
    change lift φ (FreeGroup.lift (φ ∘ g)) w = 1
    rw [he, MonoidHom.comp_apply, hw, map_one]
  exact fun b => congrFun hf b

/-- Singularity passes to dense subgroups. Only the target needs a topology. -/
public theorem singular_of_dense [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    (φ : G →* H) (hd : DenseRange φ)
    (hs : ∀ w : H ∗ FreeGroup ι,
      (∀ b : ι → H, lift (MonoidHom.id H) (FreeGroup.lift b) w = 1) → snd w = 1)
    (w : G ∗ FreeGroup ι)
    (hw : ∀ g : ι → G, lift (MonoidHom.id G) (FreeGroup.lift g) w = 1) : snd w = 1 := by
  let m := Monoid.Coprod.map φ (MonoidHom.id (FreeGroup ι))
  have hproj : snd.comp m = snd := by
    apply Monoid.Coprod.hom_ext <;> apply MonoidHom.ext <;> intro x <;> simp [m]
  rw [← DFunLike.congr_fun hproj w, MonoidHom.comp_apply]
  apply hs
  intro b
  have he : (lift (MonoidHom.id H) (FreeGroup.lift b)).comp m =
      lift φ (FreeGroup.lift b) := by
    apply Monoid.Coprod.hom_ext <;> apply MonoidHom.ext <;> intro x <;> simp [m]
  rw [← MonoidHom.comp_apply, he]
  exact identity_on_dense_range φ hd w hw b

/-- Neighborhoods in the pointwise topology contain finite agreement sets. -/
@[expose] public def HasPointwise (G Ω : Type*) [Group G] [MulAction G Ω]
    [TopologicalSpace G] : Prop :=
  ∀ (b : G) (U : Set G), U ∈ 𝓝 b ↔
    ∃ P : Finset Ω, ∀ g : G, (∀ x ∈ P, g • x = b • x) → g ∈ U

/-- A concrete pointwise topology for any permutation action. -/
@[expose, instance_reducible] public def pointwiseTopology (G Ω : Type*) [Group G] [MulAction G Ω] :
    TopologicalSpace G :=
  letI : TopologicalSpace Ω := ⊥
  TopologicalSpace.induced (fun g : G => fun x : Ω => g • x) inferInstance

public theorem hasPointwise_induced (G Ω : Type*) [Group G] [MulAction G Ω] :
    letI := pointwiseTopology G Ω
    HasPointwise G Ω := by
  let : TopologicalSpace Ω := ⊥
  let : DiscreteTopology Ω := ⟨rfl⟩
  let p := fun g : G => fun x : Ω => g • x
  let := TopologicalSpace.induced p inferInstance
  intro b U
  rw [nhds_induced p b, Filter.mem_comap]
  constructor
  · rintro ⟨V,hV,h⟩
    rw [nhds_pi,Filter.mem_pi'] at hV
    obtain ⟨P,t,ht,hsub⟩ := hV
    refine ⟨P,fun g hg => h (hsub ?_)⟩
    intro x hx
    change g • x ∈ t x
    rw [hg x hx]
    exact mem_of_mem_nhds (ht x)
  · rintro ⟨P,hP⟩
    refine ⟨Set.pi (P : Set Ω) (fun x => {b • x}),?_,fun g hg => hP g (fun x hx => hg x hx)⟩
    rw [nhds_pi,Filter.mem_pi']
    refine ⟨P,fun x => {b • x},?_,Set.Subset.rfl⟩
    intro x
    rw [nhds_discrete Ω, mem_pure]
    rfl

/-- The finite extension condition from the symplectic example implies density. -/
public theorem dense_range_of_finite_agreement [MulAction H Ω] [TopologicalSpace H]
    (φ : G →* H) (hH : HasPointwise H Ω)
    (h : ∀ b : H, ∀ P : Finset Ω, ∃ g : G, ∀ x ∈ P, φ g • x = b • x) :
    DenseRange φ := by
  intro b
  rw [mem_closure_iff]
  intro U ho hb
  obtain ⟨P,hP⟩ := (hH b U).mp (ho.mem_nhds hb)
  obtain ⟨g,hg⟩ := h b P
  exact ⟨_,hP _ hg,g,rfl⟩

section Actions
variable [MulAction G Ω] [TopologicalSpace G]

public theorem HasPointwise.eventually_fixed (hp : HasPointwise G Ω) (b : G) (x : Ω) :
    ∀ᶠ g in 𝓝 b, g • x = b • x := by
  exact (hp b _).mpr ⟨{x},fun _ h => h x (by simp)⟩

public theorem HasPointwise.continuous_iff (hp : HasPointwise G Ω)
    {Y : Type*} [TopologicalSpace Y] {f : Y → G} :
    Continuous f ↔ ∀ b : Y, ∀ x : Ω, ∀ᶠ y in 𝓝 b, f y • x = f b • x := by
  constructor
  · exact fun hc b x => hc.continuousAt.eventually (hp.eventually_fixed _ x)
  · intro h
    rw [continuous_iff_continuousAt]
    intro b V hV
    obtain ⟨P,hP⟩ := (hp _ _).mp hV
    exact ((eventually_all_finset P).mpr (fun x _ => h b x)).mono (fun _ hg => hP _ hg)

public theorem HasPointwise.topologicalGroup (hp : HasPointwise G Ω) :
    IsTopologicalGroup G where
  continuous_mul := by
    rw [hp.continuous_iff]
    intro p x
    have hf : ∀ᶠ q : G × G in 𝓝 p, q.1 • (p.2 • x) = p.1 • (p.2 • x) :=
      continuous_fst.continuousAt.eventually (hp.eventually_fixed _ _)
    have hs : ∀ᶠ q : G × G in 𝓝 p, q.2 • x = p.2 • x :=
      continuous_snd.continuousAt.eventually (hp.eventually_fixed _ _)
    exact (hf.and hs).mono (fun _ h => by rw [mul_smul, mul_smul, h.2, h.1])
  continuous_inv := by
    rw [hp.continuous_iff]
    intro g x
    apply (hp.eventually_fixed g (g⁻¹ • x)).mono
    intro b hb
    rw [inv_smul_eq_iff, hb, smul_inv_smul]

public theorem HasPointwise.t2 [FaithfulSMul G Ω] (hp : HasPointwise G Ω) :
    T2Space G := by
  let : TopologicalSpace Ω := ⊥
  let : DiscreteTopology Ω := ⟨rfl⟩
  let p := fun g : G => fun x : Ω => g • x
  have h : Continuous p := by
    apply continuous_pi
    intro x
    rw [continuous_iff_continuousAt]
    intro b V hV
    apply (hp.eventually_fixed b x).mono
    intro g he
    change g • x ∈ V
    rw [he]
    exact mem_of_mem_nhds hV
  exact T2Space.of_injective_continuous (f := p)
    (fun _ _ e => FaithfulSMul.eq_of_smul_eq_smul (congrFun e)) h

/-- Every nonempty open subset of the finite product contains a common finite
agreement box centered at any chosen point of the subset. -/
public theorem HasPointwise.box (hp : HasPointwise G Ω)
    {b : ι → G} {O : Set (ι → G)} (hO : O ∈ 𝓝 b) :
    ∃ P : Finset Ω, ∀ g : ι → G, (∀ i, ∀ x ∈ P, g i • x = b i • x) → g ∈ O := by
  classical
  rw [nhds_pi, Filter.mem_pi'] at hO
  obtain ⟨I,t,ht,hsub⟩ := hO
  choose P hP using fun i => (hp _ _).mp (ht i)
  exact ⟨I.biUnion P, fun g hg => hsub fun i hi =>
    hP i (g i) fun x hx => hg i x (Finset.mem_biUnion.mpr ⟨i,hi,hx⟩)⟩

/-- Infinitely many witnesses, Section 2. The residual conclusion in fact
does not need closedness. In a closed subgroup on a countable set it implies
density by the Baire theorem. -/
public theorem infinite_witnesses [Finite ι] [Countable Ω] (hp : HasPointwise G Ω)
    (hG : ∀ n : ℕ, Finite (Quotient (MulAction.orbitRel G (Fin n → Ω))))
    (w : Equiv.Perm Ω ∗ FreeGroup ι) (hw : snd w ≠ 1)
    (A : Set Ω) (hA : A.Infinite) (E : Ω → Set Ω) (hE : ∀ x ∈ A, (E x).Finite) :
    ∀ᶠ g : ι → G in residual (ι → G),
      {x ∈ A | lift (MonoidHom.id (Equiv.Perm Ω))
        (FreeGroup.lift (fun i => MulAction.toPerm (g i))) w x ∉ E x}.Infinite := by
  classical
  let _ := pointwiseTopology (Equiv.Perm Ω) Ω
  have hperm := hasPointwise_induced (Equiv.Perm Ω) Ω
  let _ := hperm.topologicalGroup
  let ev := fun g : ι → G => lift (MonoidHom.id (Equiv.Perm Ω))
    (FreeGroup.lift (fun i => MulAction.toPerm (g i))) w
  have hc : Continuous ev := by
    apply (continuous_evaluation (MonoidHom.id (Equiv.Perm Ω)) w).comp
      (f := fun g : ι → G => fun i => MulAction.toPerm (g i))
    apply continuous_pi
    intro i
    apply hperm.continuous_iff.mpr
    intro b x
    have hi : Continuous (fun p : ι → G => p i) := continuous_apply i
    exact hi.continuousAt.eventually (hp.eventually_fixed (b i) x)
  have hmany : ∀ᶠ g : ι → G in residual (ι → G),
      ∀ P : Finset Ω, ∃ x ∈ A \ (P : Set Ω), ev g x ∉ E x := by
    apply eventually_countable_forall.mpr
    intro P
    apply residual_of_dense_open
    · apply isOpen_iff_mem_nhds.mpr
      rintro b ⟨x,hx,he⟩
      apply (hperm.continuous_iff.mp hc b x).mono
      intro g hg
      change ev g x = ev b x at hg
      exact ⟨x,hx,by rw [hg]; exact he⟩
    · apply dense_iff_inter_open.mpr
      rintro O ho ⟨b,hb⟩
      obtain ⟨Q,hQ⟩ := hp.box (ho.mem_nhds hb)
      obtain ⟨g,x,hx,hg,he⟩ := BST.word_avoidance hG w hw b Q _
        (hA.sdiff P.finite_toSet) E (fun a ha => hE a ha.1)
      exact ⟨g,hQ g hg,x,hx,he⟩
  apply hmany.mono
  intro g hg hfin
  obtain ⟨x,hx,he⟩ := hg hfin.toFinset
  exact hx.2 (hfin.mem_toFinset.mpr ⟨hx.1,he⟩)

/-- The left-precompact sets have finite images at each point. -/
public theorem finite_point_image (hp : HasPointwise G Ω)
    (K : Set G) (hK : ∀ V ∈ 𝓝 (1 : G), ∃ F : Finset G, ∀ k ∈ K, ∃ f ∈ F, f⁻¹ * k ∈ V)
    (a : Ω) : ((fun k : G => k • a) '' K).Finite := by
  obtain ⟨F,hF⟩ := hK _ (hp.eventually_fixed 1 a)
  apply (Set.finite_range (fun f : ↥F => f.val • a)).subset
  rintro _ ⟨k,hk,rfl⟩
  obtain ⟨f,hf,he⟩ := hF k hk
  change (f⁻¹ * k) • a = (1 : G) • a at he
  rw [mul_smul, one_smul, inv_smul_eq_iff] at he
  exact ⟨⟨f,hf⟩,he.symm⟩

private theorem finite_representatives {Y J : Type*} [Finite J]
    (c : Y → J) : ∃ S : Finset Y, ∀ y : Y, ∃ x ∈ S, c x = c y := by
  classical
  choose r hr using fun j : Set.range c => j.property
  let S := (Set.finite_range r).toFinset
  exact ⟨S,fun y => ⟨r ⟨c y,Set.mem_range_self y⟩,
    (Set.finite_range r).mem_toFinset.mpr (Set.mem_range_self _), hr _⟩⟩

omit [TopologicalSpace G] in
public theorem point_orbit_representatives
    (hG : ∀ n : ℕ, Finite (Quotient (MulAction.orbitRel G (Fin n → Ω)))) :
    ∃ P : Finset Ω, ∀ a : Ω, ∃ x ∈ P, ∃ g : G, g • x = a := by
  let R := MulAction.orbitRel G (Fin 1 → Ω)
  let _ : Finite (Quotient R) := hG _
  obtain ⟨S,hS⟩ := finite_representatives (fun a : Ω => Quotient.mk R (fun _ => a))
  refine ⟨S,?_⟩
  intro a
  obtain ⟨x,hx,he⟩ := hS a
  obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp
    (MulAction.orbitRel_apply.mp (Quotient.exact he.symm))
  exact ⟨x,hx,g,congrFun hg 0⟩

public theorem oligomorphic_not_precompact [Infinite Ω] (hp : HasPointwise G Ω)
    (hG : ∀ n : ℕ, Finite (Quotient (MulAction.orbitRel G (Fin n → Ω)))) :
    ¬ ∀ V ∈ 𝓝 (1 : G), ∃ F : Finset G, ∀ a : G, ∃ f ∈ F, f⁻¹ * a ∈ V := by
  intro hall
  obtain ⟨P,hP⟩ := point_orbit_representatives hG
  have hfin := Set.finite_iUnion (fun x : ↥P =>
    finite_point_image hp Set.univ (fun V hV => by
      obtain ⟨F,hF⟩ := hall V hV
      exact ⟨F,fun a _ => hF a⟩) x.val)
  apply Set.infinite_univ (α := Ω)
  apply hfin.subset
  intro a _
  obtain ⟨x,hx,g,hg⟩ := hP a
  exact Set.mem_iUnion.mpr ⟨⟨x,hx⟩,g,Set.mem_univ _,hg⟩

/-- Record a tuple of anchors and its image together. Equal colours give
exactly the two pointwise stabilizers in the double-coset covering. -/
public theorem oligomorphic_roelcke (hp : HasPointwise G Ω)
    (hG : ∀ n : ℕ, Finite (Quotient (MulAction.orbitRel G (Fin n → Ω)))) :
    ∀ V ∈ 𝓝 (1 : G), ∃ F : Finset G, ∀ a : G,
      ∃ u ∈ V, ∃ f ∈ F, ∃ v ∈ V, a = u * f * v := by
  classical
  intro V hV
  obtain ⟨P,hP⟩ := (hp _ _).mp hV
  let e := Fintype.equivFin (↥P ⊕ ↥P)
  let R := MulAction.orbitRel G (Fin (Fintype.card (↥P ⊕ ↥P)) → Ω)
  let _ : Finite (Quotient R) := hG _
  let t (a : G) : ↥P ⊕ ↥P → Ω := Sum.elim Subtype.val (fun x => a • x.val)
  obtain ⟨F,hF⟩ := finite_representatives (fun a : G => Quotient.mk R (t a ∘ e.symm))
  refine ⟨F,?_⟩
  intro a
  obtain ⟨f,hf,he⟩ := hF a
  obtain ⟨u,hu⟩ := MulAction.mem_orbit_iff.mp
    (MulAction.orbitRel_apply.mp (Quotient.exact he.symm))
  have hat (j : ↥P ⊕ ↥P) : u • t f j = t a j := by
    simpa only [Pi.smul_apply,Function.comp_apply,Equiv.symm_apply_apply] using congrFun hu (e j)
  refine ⟨u,hP u ?_,f,hf,(u * f)⁻¹ * a,hP _ ?_,by rw [mul_inv_cancel_left]⟩
  · intro x hx
    rw [one_smul]
    exact hat (.inl ⟨x,hx⟩)
  · intro x hx
    rw [mul_smul,one_smul,inv_smul_eq_iff,mul_smul]
    exact (hat (.inr ⟨x,hx⟩)).symm

/-- A closed symmetric identity neighborhood may be shrunk to one
with trivial core in a faithful oligomorphic permutation action. -/
public theorem trivial_core [FaithfulSMul G Ω] (hp : HasPointwise G Ω)
    (hG : ∀ n : ℕ, Finite (Quotient (MulAction.orbitRel G (Fin n → Ω))))
    {V : Set G} (hV : V ∈ 𝓝 (1 : G)) :
    ∃ U ∈ 𝓝 (1 : G), U ⊆ V ∧ IsClosed U ∧ U⁻¹ = U ∧ BST.coreSet U = {1} := by
  classical
  obtain ⟨P,hP⟩ := (hp _ _).mp hV
  obtain ⟨R,hR⟩ := point_orbit_representatives hG
  let S := P ∪ R
  let U := {g : G | ∀ x ∈ S, g • x = x}
  refine ⟨U,(hp _ _).mpr ⟨S,fun _ h x hx => by rw [h x hx,one_smul]⟩,?_,?_,?_,?_⟩
  · intro g hg
    exact hP g (fun x hx => by rw [one_smul]; exact hg x (Finset.mem_union_left _ hx))
  · apply isClosed_iff_frequently.mpr
    intro b hb x hx
    obtain ⟨g,hg,he⟩ := (hb.and_eventually (hp.eventually_fixed b x)).exists
    exact he.symm.trans (hg x hx)
  · ext g
    simp only [U,Set.mem_inv,Set.mem_ofPred,inv_smul_eq_iff]
    exact forall_congr' (fun _ => forall_congr' fun _ => eq_comm)
  · ext g
    constructor
    · intro hg
      apply FaithfulSMul.eq_of_smul_eq_smul (α := Ω)
      intro a
      obtain ⟨x,hx,h,rfl⟩ := hR a
      have he := hg h x (Finset.mem_union_right _ hx)
      rw [mul_smul,inv_smul_eq_iff,mul_smul] at he
      rwa [one_smul]
    · rintro rfl h x _
      simp

public theorem HasPointwise.subgroup (hp : HasPointwise G Ω) (S : Subgroup G) :
    HasPointwise S Ω := by
  intro b U
  rw [nhds_subtype (S : Set G) b, Filter.mem_comap]
  constructor
  · rintro ⟨V,hV,hsub⟩
    obtain ⟨P,hP⟩ := (hp _ _).mp hV
    exact ⟨P,fun g hg => hsub (hP g.val hg)⟩
  · rintro ⟨P,hP⟩
    exact ⟨{g : G | ∀ x ∈ P, g • x = b.val • x},
      (hp _ _).mpr ⟨P,fun _ h => h⟩,fun g hg => hP g hg⟩

end Actions

/-- The permutation topology on a countable set is Polish. The map
recording a permutation and its inverse has closed image. -/
public theorem perm_polish (Ω : Type*) [Countable Ω] :
    letI := pointwiseTopology (Equiv.Perm Ω) Ω
    PolishSpace (Equiv.Perm Ω) := by
  let _ := pointwiseTopology (Equiv.Perm Ω) Ω
  let _ : TopologicalSpace Ω := ⊥
  let _ : DiscreteTopology Ω := ⟨rfl⟩
  let _ := (hasPointwise_induced (Equiv.Perm Ω) Ω).topologicalGroup
  let p := fun g : Equiv.Perm Ω => fun x : Ω => g x
  let F := fun g : Equiv.Perm Ω => (p g,p g⁻¹)
  let _ : PolishSpace ((Ω → Ω) × (Ω → Ω)) := ⟨⟩
  have hp : IsInducing p := ⟨rfl⟩
  have hf : Continuous F := hp.continuous.prodMk (hp.continuous.comp continuous_inv)
  have he : IsEmbedding F := ⟨IsInducing.of_comp hf continuous_fst hp,by
    intro g h e
    exact Equiv.Perm.ext (congrFun (congrArg Prod.fst e))⟩
  have hcl : IsClosed (Set.range F) := by
    apply isClosed_iff_frequently.mpr
    intro b hb
    have fixed {f : ((Ω → Ω) × (Ω → Ω)) → Ω} (h : Continuous f) :
        ∀ᶠ y in 𝓝 b, f y = f b := by
      exact (h.continuousAt (x := b)).preimage_mem_nhds (t := {f b})
        (by rw [nhds_discrete,mem_pure]; rfl)
    have hl : Function.LeftInverse b.2 b.1 := by
      intro x
      have h₁ := fixed ((continuous_apply x).comp continuous_fst)
      have h₂ := fixed ((continuous_apply (b.1 x)).comp continuous_snd)
      obtain ⟨y,⟨g,rfl⟩,h,k⟩ := (hb.and_eventually (h₁.and h₂)).exists
      change g x = b.1 x at h
      change g.symm (b.1 x) = b.2 (b.1 x) at k
      rw [← k,← h,Equiv.symm_apply_apply]
    have hr : Function.RightInverse b.2 b.1 := by
      intro x
      have h₁ := fixed ((continuous_apply x).comp continuous_snd)
      have h₂ := fixed ((continuous_apply (b.2 x)).comp continuous_fst)
      obtain ⟨y,⟨g,rfl⟩,h,k⟩ := (hb.and_eventually (h₁.and h₂)).exists
      change g.symm x = b.2 x at h
      change g (b.2 x) = b.1 (b.2 x) at k
      rw [← k,← h,Equiv.apply_symm_apply]
    exact ⟨⟨b.1,b.2,hl,hr⟩,rfl⟩
  exact (IsClosedEmbedding.mk he hcl).polishSpace

/-- Closed permutation groups on countable sets give dense sets of
tuples with infinitely many witnesses. -/
public theorem dense_infinite_witnesses [Countable Ω] [Finite ι] (D : Subgroup (Equiv.Perm Ω)) :
    letI := pointwiseTopology (Equiv.Perm Ω) Ω
    IsClosed (D : Set (Equiv.Perm Ω)) →
    (∀ n : ℕ, Finite (Quotient (MulAction.orbitRel D (Fin n → Ω)))) →
    ∀ w : Equiv.Perm Ω ∗ FreeGroup ι, snd w ≠ 1 →
    ∀ A : Set Ω, A.Infinite → ∀ E : Ω → Set Ω, (∀ x ∈ A, (E x).Finite) →
    Dense {g : ι → D | {x ∈ A | lift (MonoidHom.id (Equiv.Perm Ω))
      (FreeGroup.lift (fun i => MulAction.toPerm (g i))) w x ∉ E x}.Infinite} := by
  let _ := pointwiseTopology (Equiv.Perm Ω) Ω
  let _ := perm_polish Ω
  intro hcl hD w hw A hA E hE
  let _ : PolishSpace D := hcl.polishSpace
  exact dense_of_mem_residual (infinite_witnesses
    ((hasPointwise_induced (Equiv.Perm Ω) Ω).subgroup D) hD w hw A hA E hE)

public theorem shrinking_core {U V K : Set G} (h : U ⊆ V) :
    K * BST.coreSet U ⊆ K * BST.coreSet V :=
  Set.mul_subset_mul Set.Subset.rfl (fun _ hz x => h (hz x))

/-- The neighborhood in the uniform escape theorem can be chosen with
trivial core in every faithful oligomorphic permutation action. -/
public theorem oligomorphic_escape [Infinite Ω] [MulAction G Ω] [FaithfulSMul G Ω]
    [TopologicalSpace G] (hp : HasPointwise G Ω)
    (hG : ∀ n : ℕ, Finite (Quotient (MulAction.orbitRel G (Fin n → Ω)))) :
    ∃ U ∈ 𝓝 (1 : G), IsClosed U ∧ U⁻¹ = U ∧ BST.coreSet U = {1} ∧
      ∀ (r : ℕ) (w : G ∗ FreeGroup (Fin r)), snd w ≠ 1 →
      ∀ B : Fin r → Set G, (∀ i, IsOpen (B i) ∧ (B i).Nonempty) →
      ∀ K : Set G, (∀ V ∈ 𝓝 (1 : G), ∃ F : Finset G, ∀ k ∈ K, ∃ f ∈ F, f⁻¹ * k ∈ V) →
      ∃ g : Fin r → G, (∀ i, g i ∈ B i) ∧
        lift (MonoidHom.id G) (FreeGroup.lift g) w ∉ K * BST.coreSet U := by
  let _ := hp.topologicalGroup
  obtain ⟨V,hV,_,_,he⟩ := BST.uniform_escape (oligomorphic_roelcke hp hG)
    (oligomorphic_not_precompact hp hG)
  obtain ⟨U,hU,hs,hcl,hi,hc⟩ := trivial_core hp hG hV
  refine ⟨U,hU,hcl,hi,hc,?_⟩
  intro r w hw B hB K hK
  obtain ⟨g,hg,h⟩ := he r w hw B hB K hK
  exact ⟨g,hg,fun hx => h (shrinking_core hs hx)⟩

section Products
variable {T : Type*} [CommGroup T] [TopologicalSpace T]
  [IsTopologicalGroup T] [CompactSpace T] [Infinite T]

omit [Infinite T] in
private theorem compact_left_cover (V : Set T) (hV : V ∈ 𝓝 (1 : T)) :
    ∃ F : Finset T, ∀ t : T, ∃ f ∈ F, f⁻¹ * t ∈ V := by
  let U := fun x : T => {y : T | x⁻¹ * y ∈ V}
  have ho (x : T) : U x ∈ 𝓝 x := by
    have h : Continuous (fun y : T => x⁻¹ * y) := continuous_const.mul continuous_id
    exact h.continuousAt.preimage_mem_nhds (by simpa using hV)
  obtain ⟨F,hF⟩ := CompactSpace.elim_nhds_subcover U ho
  refine ⟨F,fun t => ?_⟩
  change ∃ f ∈ F, t ∈ U f
  have hm : t ∈ ⋃ x ∈ F, U x := by rw [hF]; exact Set.mem_univ _
  obtain ⟨x,hx,ht⟩ := Set.mem_iUnion₂.mp hm
  exact ⟨x,hx,ht⟩

private theorem compact_nontrivial_neighbors (V : Set T) (hV : V ∈ 𝓝 (1 : T)) :
    ∃ t ∈ V, t ≠ 1 := by
  by_contra! h
  have ho : IsOpen ({1} : Set T) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ rfl
    exact mem_of_superset hV h
  let _ := discreteTopology_of_isOpen_singleton_one ho
  exact Infinite.not_finite (finite_of_compact_of_discrete (X := T))

/-- Properties used in the compact central factor example. -/
@[expose] public def NontrivialCores (X : Type*) [Group X] [TopologicalSpace X] : Prop :=
  (∀ V ∈ 𝓝 (1 : X), ∃ F : Finset X, ∀ a : X,
    ∃ u ∈ V, ∃ f ∈ F, ∃ v ∈ V, a = u * f * v) ∧
  (¬ ∀ V ∈ 𝓝 (1 : X), ∃ F : Finset X, ∀ a : X, ∃ f ∈ F, f⁻¹ * a ∈ V) ∧
  (∀ V ∈ 𝓝 (1 : X), ∃ z ∈ BST.coreSet V, z ≠ 1)

/-- Taking a product with an infinite compact abelian group makes every
identity neighborhood have nontrivial core. -/
public theorem compact_factor [TopologicalSpace G]
    (hr : ∀ V ∈ 𝓝 (1 : G), ∃ F : Finset G, ∀ a : G,
      ∃ u ∈ V, ∃ f ∈ F, ∃ v ∈ V, a = u * f * v)
    (hn : ¬ ∀ V ∈ 𝓝 (1 : G), ∃ F : Finset G, ∀ a : G, ∃ f ∈ F, f⁻¹ * a ∈ V) :
    NontrivialCores (G × T) := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro V hV
    change V ∈ 𝓝 ((1 : G),(1 : T)) at hV
    rw [nhds_prod_eq,Filter.mem_prod_iff] at hV
    obtain ⟨A,hA,B,hB,sub⟩ := hV
    obtain ⟨F,hF⟩ := hr A hA
    obtain ⟨E,hE⟩ := compact_left_cover B hB
    refine ⟨F ×ˢ E,?_⟩
    rintro ⟨g,t⟩
    obtain ⟨u,hu,f,hf,v,hv,he⟩ := hF g
    obtain ⟨e,he',het⟩ := hE t
    exact ⟨(u,1), sub ⟨hu,mem_of_mem_nhds hB⟩,
      (f,e),Finset.mem_product.mpr ⟨hf,he'⟩,
      (v,e⁻¹ * t),sub ⟨hv,het⟩,by simp [Prod.mk_mul_mk,he]⟩
  · intro h
    apply hn
    intro V hV
    have hc : Continuous (Prod.fst : G × T → G) := continuous_fst
    obtain ⟨F,hF⟩ := h _ (hc.continuousAt.preimage_mem_nhds hV)
    refine ⟨F.image Prod.fst,?_⟩
    intro g
    obtain ⟨f,hf,he⟩ := hF (g,1)
    exact ⟨f.1,Finset.mem_image_of_mem _ hf,he⟩
  · intro V hV
    have hc : Continuous (fun t : T => ((1 : G),t)) := continuous_const.prodMk continuous_id
    obtain ⟨t,ht,hte⟩ := compact_nontrivial_neighbors _ ((hc.continuousAt (x := 1)).preimage_mem_nhds hV)
    refine ⟨(1,t),?_,fun he => hte (congrArg Prod.snd he)⟩
    rintro ⟨g,b⟩
    have eq : (g,b)⁻¹ * ((1,t) * (g,b)) = (1,t) := by
      change (g⁻¹ * (1 * g),b⁻¹ * (t * b)) = (1,t)
      rw [one_mul,inv_mul_cancel,mul_comm t b,inv_mul_cancel_left]
    rw [eq]
    exact ht

/-- The manuscript's example, valid with the circle or any infinite
compact abelian group as second factor. -/
public theorem symmetric_compact_factor (T : Type*) [CommGroup T] [TopologicalSpace T]
    [IsTopologicalGroup T] [CompactSpace T] [Infinite T] :
    letI := pointwiseTopology (Equiv.Perm ℕ) ℕ
    NontrivialCores (Equiv.Perm ℕ × T) := by
  let _ := pointwiseTopology (Equiv.Perm ℕ) ℕ
  have h := hasPointwise_induced (Equiv.Perm ℕ) ℕ
  exact compact_factor (oligomorphic_roelcke h Examples.sym_oligomorphic)
    (oligomorphic_not_precompact h Examples.sym_oligomorphic)

/-- An explicit compact abelian factor, the countable product of the
group of order two. -/
public theorem nontrivial_core_example :
    letI := pointwiseTopology (Equiv.Perm ℕ) ℕ
    letI : TopologicalSpace (Multiplicative (Fin 2)) := ⊥
    NontrivialCores (Equiv.Perm ℕ × (ℕ → Multiplicative (Fin 2))) := by
  let _ := pointwiseTopology (Equiv.Perm ℕ) ℕ
  let _ : TopologicalSpace (Multiplicative (Fin 2)) := ⊥
  let _ : DiscreteTopology (Multiplicative (Fin 2)) := ⟨rfl⟩
  let _ : Finite (Multiplicative (Fin 2)) := inferInstanceAs (Finite (Fin 2))
  let _ : CompactSpace (Multiplicative (Fin 2)) := ⟨Set.finite_univ.isCompact⟩
  exact symmetric_compact_factor (ℕ → Multiplicative (Fin 2))

/-- A Polish topological group exhibiting all three properties. -/
public theorem polish_nontrivial_core_example :
    letI := pointwiseTopology (Equiv.Perm ℕ) ℕ
    letI : TopologicalSpace (Multiplicative (Fin 2)) := ⊥
    IsTopologicalGroup (Equiv.Perm ℕ × (ℕ → Multiplicative (Fin 2))) ∧
    PolishSpace (Equiv.Perm ℕ × (ℕ → Multiplicative (Fin 2))) ∧
    NontrivialCores (Equiv.Perm ℕ × (ℕ → Multiplicative (Fin 2))) := by
  let _ := pointwiseTopology (Equiv.Perm ℕ) ℕ
  let _ : TopologicalSpace (Multiplicative (Fin 2)) := ⊥
  let _ : DiscreteTopology (Multiplicative (Fin 2)) := ⟨rfl⟩
  let _ : Finite (Multiplicative (Fin 2)) := inferInstanceAs (Finite (Fin 2))
  let _ : PolishSpace (Equiv.Perm ℕ) := perm_polish ℕ
  let _ := (hasPointwise_induced (Equiv.Perm ℕ) ℕ).topologicalGroup
  let _ : PolishSpace (Multiplicative (Fin 2)) := inferInstance
  let _ : PolishSpace (ℕ → Multiplicative (Fin 2)) := inferInstance
  exact ⟨inferInstance, inferInstance, nontrivial_core_example⟩
end Products

end MixedIdentities
