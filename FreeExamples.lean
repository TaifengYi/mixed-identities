module

public import Relative

/-!
# Singular relations and examples of free products

The two situations at the end of Section 4. A transposition creates an
obstruction for every nontrivial second factor. In contrast, reserving one
generator of a dense free sequence gives a nontrivial cyclic first factor
over which the other generators remain free.
-/

open Filter Topology Monoid.Coprod

namespace MixedIdentities

section Swaps

open Equiv
variable {Ω : Type*} [DecidableEq Ω]

private theorem swap_six (x y : Ω) : Equiv.swap x y ^ 6 = 1 := by
  rw [show 6 = 2 * 3 from rfl, pow_mul, pow_two, swap_mul_self, one_pow]

private theorem adjacent_six (x y z : Ω) (hy : x ≠ y) (hz : x ≠ z) :
    (Equiv.swap x y * Equiv.swap x z) ^ 6 = 1 := by
  by_cases h : y = z
  · subst z
    rw [swap_mul_self, one_pow]
  have h₁ : Equiv.swap x y * Equiv.swap x z * Equiv.swap x y = Equiv.swap y z := by
    rw [swap_comm x z, swap_mul_swap_mul_swap hz.symm (Ne.symm h)]
  have h₂ : Equiv.swap x z * Equiv.swap x y * Equiv.swap x z = Equiv.swap y z := by
    rw [swap_comm x y, swap_mul_swap_mul_swap hy.symm h, swap_comm z y]
  have h₃ : (Equiv.swap x y * Equiv.swap x z) ^ 3 = 1 := by
    calc
      _ = (Equiv.swap x y * Equiv.swap x z * Equiv.swap x y) *
          (Equiv.swap x z * Equiv.swap x y * Equiv.swap x z) := by
        simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ = _ := by rw [h₁, h₂, swap_mul_self]
  rw [show 6 = 3 * 2 from rfl, pow_mul, h₃, one_pow]

private theorem swap_pair_six (x y z w : Ω) (h : x ≠ y) (k : z ≠ w) :
    (Equiv.swap x y * Equiv.swap z w) ^ 6 = 1 := by
  by_cases hxz : x = z
  · subst z
    exact adjacent_six x y w h k
  by_cases hxw : x = w
  · subst w
    rw [swap_comm z x]
    exact adjacent_six x y z h k.symm
  by_cases hyz : y = z
  · subst z
    rw [swap_comm x y]
    exact adjacent_six y x w h.symm k
  by_cases hyw : y = w
  · subst w
    rw [swap_comm x y, swap_comm z y]
    exact adjacent_six y x z h.symm k.symm
  have hc : Commute (Equiv.swap x y) (Equiv.swap z w) := by
    show Equiv.swap x y * Equiv.swap z w = Equiv.swap z w * Equiv.swap x y
    rw [mul_swap_eq_swap_mul, swap_apply_of_ne_of_ne (Ne.symm hxz) (Ne.symm hyz),
      swap_apply_of_ne_of_ne (Ne.symm hxw) (Ne.symm hyw)]
  rw [hc.mul_pow, swap_six, swap_six, mul_one]

/-- A transposition times a conjugate transposition has order dividing six. -/
public theorem transposition_relation (x y : Ω) (h : x ≠ y) (g : Perm Ω) :
    (Equiv.swap x y * g * (Equiv.swap x y)⁻¹ * g⁻¹) ^ 6 = 1 := by
  rw [swap_inv, mul_assoc (Equiv.swap x y) g, mul_swap_eq_swap_mul, ← mul_assoc,
    mul_inv_cancel_right]
  exact swap_pair_six _ _ _ _ h (g.injective.ne h)

end Swaps

section Product

variable {A B : Type*} [Group A] [Group B]

private def actLeft (B : Type*) (A : Type*) [Group A] :
    A →* Equiv.Perm (A × B × ℤ) where
  toFun a :=
    { toFun := fun p => (a * p.1, p.2)
      invFun := fun p => (a⁻¹ * p.1, p.2)
      left_inv := fun _ => by simp
      right_inv := fun _ => by simp }
  map_one' := Equiv.Perm.ext fun _ => by simp
  map_mul' a b := Equiv.Perm.ext fun _ => by simp [Equiv.Perm.mul_apply, mul_assoc]

private def weight [DecidableEq A] [DecidableEq B] (a : A) (b : B) : ℤ :=
  if a = 1 ∧ b = 1 then 1 else 0

/-- The right regular action, with a change of origin in the integer coordinate. -/
private def actRight (A B : Type*) [Group A] [Group B] [DecidableEq A] [DecidableEq B] :
    B →* Equiv.Perm (A × B × ℤ) where
  toFun b :=
    { toFun := fun (x, y, n) => (x, b * y, n - weight x y + weight x (b * y))
      invFun := fun (x, y, n) => (x, b⁻¹ * y, n - weight x y + weight x (b⁻¹ * y))
      left_inv := fun p => by rcases p with ⟨x,y,n⟩; simp
      right_inv := fun p => by rcases p with ⟨x,y,n⟩; simp }
  map_one' := Equiv.Perm.ext fun p => by rcases p with ⟨x,y,n⟩; simp
  map_mul' a b := Equiv.Perm.ext fun p => by
    rcases p with ⟨x,y,n⟩
    simp [Equiv.Perm.mul_apply, mul_assoc]

/-- The commutator translates the integer coordinate above (1,1) by −1.
This detects every positive power without requiring a normal form theorem. -/
public theorem coprod_commutator_power_ne_one (a : A) (b : B) (ha : a ≠ 1) (hb : b ≠ 1)
    (k : ℕ) (hk : k ≠ 0) :
    (inl a * inr b * (inl a)⁻¹ * (inr b)⁻¹ : A ∗ B) ^ k ≠ 1 := by
  classical
  let p := lift (actLeft B A) (actRight A B)
  let w : A ∗ B := inl a * inr b * (inl a)⁻¹ * (inr b)⁻¹
  have move (n : ℤ) : p w (1, 1, n) = (1, 1, n - 1) := by
    simp only [w, p, map_mul, ← map_inv, lift_apply_inl, lift_apply_inr,
      Equiv.Perm.mul_apply]
    simp [actLeft, actRight, weight, ha, hb]
  have iter (j : ℕ) : p (w ^ j) (1, 1, 0) = (1, 1, -(j : ℤ)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', map_mul, Equiv.Perm.mul_apply, ih, move]
      simp [sub_eq_add_neg, add_comm]
  intro h
  change w ^ k = 1 at h
  have fail := iter k
  rw [h, map_one, Equiv.Perm.one_apply] at fail
  simp [hk] at fail

end Product

/-- The singular mixed identity of Section 1. The three clauses assert
nontriviality of the word, singularity and triviality of every evaluation. -/
public theorem transposition_mixed_identity {Ω : Type*} [DecidableEq Ω]
    (x y : Ω) (h : x ≠ y) :
    let a := Equiv.swap x y
    let b := FreeGroup.of ()
    let w := (inl a * inr b * (inl a)⁻¹ * (inr b)⁻¹ : Equiv.Perm Ω ∗ FreeGroup Unit) ^ 6
    w ≠ 1 ∧ snd w = 1 ∧
      ∀ g : Unit → Equiv.Perm Ω, lift (MonoidHom.id _) (FreeGroup.lift g) w = 1 := by
  have ha : Equiv.swap x y ≠ 1 := fun he => h (Equiv.swap_eq_refl_iff.mp he)
  refine ⟨coprod_commutator_power_ne_one _ _ ha (FreeGroup.of_ne_one _) 6 (by decide),
    by simp, ?_⟩
  intro g
  simpa only [map_pow, map_mul, map_inv, lift_apply_inl, lift_apply_inr,
    MonoidHom.id_apply, FreeGroup.lift_apply_of] using transposition_relation x y h (g ())

/-- One transposition in the constants rules out an embedded free product
with *any* nontrivial second subgroup, regardless of freeness. -/
public theorem transposition_obstructs_free_product {Ω : Type*} [DecidableEq Ω]
    (x y : Ω) (h : x ≠ y) (D F : Subgroup (Equiv.Perm Ω))
    (hD : Equiv.swap x y ∈ D) (hF : F ≠ ⊥) :
    ¬ Function.Injective (lift D.subtype F.subtype) := by
  let a : D := ⟨Equiv.swap x y, hD⟩
  have ha : a ≠ 1 := fun he => h (Equiv.swap_eq_refl_iff.mp (congrArg D.subtype he))
  let _ := (F.nontrivial_iff_ne_bot).mpr hF
  obtain ⟨b, hb⟩ := exists_ne (1 : F)
  intro hi
  apply coprod_commutator_power_ne_one a b ha hb 6 (by decide)
  apply hi
  rw [map_one, map_pow, map_mul, map_mul, map_mul, map_inv, map_inv,
    lift_apply_inl, lift_apply_inr]
  exact transposition_relation x y h (F.subtype b)

section Relative

variable {G : Type*} [Group G]

/-- A freely generating sequence splits as a free product of the group
generated by the first term and the group generated by the tail. -/
public theorem split_first_generator (g : ℕ → G) (hf : Function.Injective (FreeGroup.lift g)) :
    let D := Subgroup.zpowers (g 0)
    let F := (FreeGroup.lift (g ∘ Nat.succ)).range
    D ≠ ⊥ ∧ Countable D ∧ Function.Injective (lift D.subtype F.subtype) := by
  let D := Subgroup.zpowers (g 0)
  let T := FreeGroup.lift (g ∘ Nat.succ)
  let F := T.range
  let a : D := ⟨g 0, Subgroup.mem_zpowers _⟩
  have hn : D ≠ ⊥ := by
    apply Subgroup.zpowers_ne_bot.mpr
    intro bad
    apply FreeGroup.of_ne_one 0
    apply hf
    rw [FreeGroup.lift_apply_of, map_one, bad]
  have hc : Countable D := by
    apply Set.countable_coe_iff.mpr
    exact (Set.countable_range (fun n : ℤ => g 0 ^ n)).mono fun _ h =>
      Subgroup.mem_zpowers_iff.mp h
  refine ⟨hn, hc, ?_⟩
  let φ : FreeGroup ℕ →* D ∗ F := FreeGroup.lift (fun
    | 0 => inl a
    | i+1 => inr (T.rangeRestrict (FreeGroup.of i)))
  have he : (lift D.subtype F.subtype).comp φ = FreeGroup.lift g := by
    apply FreeGroup.ext_hom
    intro i
    cases i with
    | zero => simp [φ, a]
    | succ i =>
      rw [MonoidHom.comp_apply]
      simp only [φ, FreeGroup.lift_apply_of, lift_apply_inr]
      change FreeGroup.lift (g ∘ Nat.succ) (FreeGroup.of i) = (g ∘ Nat.succ) i
      exact FreeGroup.lift_apply_of
  have hs : Function.Surjective φ := by
    intro w
    induction w using Monoid.Coprod.induction_on with
    | inl d =>
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp d.property
      have hd : a ^ n = d := Subtype.ext (by rw [Subgroup.coe_zpow]; exact hn)
      refine ⟨FreeGroup.of 0 ^ n, ?_⟩
      rw [map_zpow]
      simp [φ, ← map_zpow, hd]
    | inr f =>
      obtain ⟨x, hx⟩ := T.rangeRestrict_surjective f
      have eq : φ.comp (FreeGroup.map Nat.succ) = inr.comp T.rangeRestrict := by
        apply FreeGroup.ext_hom
        intro i
        simp [φ, FreeGroup.map.of]
      exact ⟨FreeGroup.map Nat.succ x, by rw [← MonoidHom.comp_apply, eq,
        MonoidHom.comp_apply, hx]⟩
    | mul u v h k =>
      obtain ⟨x, rfl⟩ := h
      obtain ⟨y, rfl⟩ := k
      exact ⟨x*y, map_mul φ x y⟩
  rw [← he] at hf
  exact Function.Injective.of_comp_right (f := lift D.subtype F.subtype) (g := φ) hf hs

/-- The evaluation homomorphism identifies the abstract free product
with the subgroup generated inside the ambient group. -/
public theorem generated_is_free_product (D F : Subgroup G)
    (h : Function.Injective (lift D.subtype F.subtype)) :
    Nonempty ((D ∗ F) ≃* ↥(D ⊔ F)) := by
  let p := lift D.subtype F.subtype
  have eq : p.range = D ⊔ F := by
    simp [p, range_lift]
  rw [← eq]
  exact ⟨MulEquiv.ofBijective p.rangeRestrict
    ⟨fun _ _ he => h (congrArg p.range.subtype he), p.rangeRestrict_surjective⟩⟩

variable [TopologicalSpace G]

/-- A retraction onto a dense subgroup killing a nontrivial subgroup
cannot be continuous for the subspace topologies. -/
public theorem discontinuous_retraction [T2Space G] {D : Subgroup G} (hD : D ≠ ⊥)
    {J : Type*} {g : J → G} (hd : DenseRange g)
    (ρ : (lift D.subtype (FreeGroup.lift g)).range →* FreeGroup J)
    (hρ : ∀ w, ρ ((lift D.subtype (FreeGroup.lift g)).rangeRestrict w) = snd w) :
    ¬ Continuous (fun p => FreeGroup.lift g (ρ p)) := by
  let π := lift D.subtype (FreeGroup.lift g)
  let j : J → π.range := fun i => π.rangeRestrict (inr (FreeGroup.of i))
  have hj : DenseRange j := by
    intro p
    apply closure_subtype.mpr
    apply closure_mono _ (hd p.val)
    rintro _ ⟨i, rfl⟩
    exact ⟨j i, ⟨i, rfl⟩, by simp [j, π]⟩
  intro hc
  have eq : (fun p => FreeGroup.lift g (ρ p)) = π.range.subtype := by
    apply hj.equalizer hc continuous_subtype_val
    funext i
    simp [j, π, hρ]
  let _ := D.nontrivial_iff_ne_bot.mpr hD
  obtain ⟨d, hd⟩ := exists_ne (1 : D)
  apply hd
  apply D.subtype_injective
  have bad := congrFun eq (π.rangeRestrict (inl d))
  simpa [π, hρ] using bad.symm

variable [IsTopologicalGroup G]

/-- In these groups every point is approached by other points. -/
public theorem roelcke_no_isolated_points
    (hr : ∀ V ∈ 𝓝 (1 : G), ∃ F : Finset G, ∀ a : G,
      ∃ u ∈ V, ∃ f ∈ F, ∃ v ∈ V, a = u * f * v)
    (hn : ¬ ∀ V ∈ 𝓝 (1 : G), ∃ F : Finset G, ∀ a : G, ∃ f ∈ F, f⁻¹ * a ∈ V)
    (x : G) : (𝓝[≠] x).NeBot := by
  rw [Filter.neBot_iff, ne_eq, ← Filter.empty_mem_iff_bot]
  intro h
  obtain ⟨W,hW,he⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp h
  have hsingle : ({x} : Set G) ∈ 𝓝 x := by
    apply Filter.mem_of_superset hW
    intro y hy
    by_contra bad
    exact he ⟨hy,bad⟩
  rw [← map_mul_left_nhds_one x, Filter.mem_map] at hsingle
  have hunit : ({1} : Set G) ∈ 𝓝 (1 : G) := by
    apply Filter.mem_of_superset hsingle
    intro y hy
    change x * y = x at hy
    exact mul_left_cancel (hy.trans (mul_one x).symm)
  obtain ⟨F, hF⟩ := hr _ hunit
  apply hn
  intro V hV
  refine ⟨F, ?_⟩
  intro a
  obtain ⟨u, rfl, f, hf, v, rfl, rfl⟩ := hF a
  exact ⟨f, hf, by simpa using mem_of_mem_nhds hV⟩

omit [Group G] [IsTopologicalGroup G] in
/-- Removing the first term of a dense sequence preserves density when
there are no isolated points. -/
public theorem dense_tail [T1Space G] {g : ℕ → G} (hd : DenseRange g)
    [h : (𝓝[≠] (g 0)).NeBot] : DenseRange (g ∘ Nat.succ) := by
  apply Dense.mono _ ((show Dense (Set.range g) from hd).sdiff_singleton (g 0))
  rintro _ ⟨⟨n,rfl⟩,h₁⟩
  cases n with
  | zero => exact False.elim (h₁ rfl)
  | succ n => exact ⟨n, rfl⟩


/-- For every choice of separation set satisfying the word tests,
some nontrivial countable cyclic group of constants admits a dense free
complement with the same separation property and no free product relations. -/
public theorem exists_dense_free_product [PolishSpace G]
    (hr : ∀ V ∈ 𝓝 (1 : G), ∃ F : Finset G, ∀ a : G,
      ∃ u ∈ V, ∃ f ∈ F, ∃ v ∈ V, a = u * f * v)
    (hn : ¬ ∀ V ∈ 𝓝 (1 : G), ∃ F : Finset G, ∀ a : G, ∃ f ∈ F, f⁻¹ * a ∈ V)
    {C : Set G} (hc : 1 ∈ C) (ht : BST.GoodTests C) :
    ∃ (d : G) (a : ℕ → G),
      let D := Subgroup.zpowers d
      let F := (FreeGroup.lift a).range
      D ≠ ⊥ ∧ Countable D ∧ DenseRange a ∧ Function.Injective (FreeGroup.lift a) ∧
      (↑F : Set G) ∩ C = {1} ∧ Function.Injective (lift D.subtype F.subtype) := by
  have he : Dense {g : ℕ → G | BST.Relative ⊥ C g} :=
    dense_of_mem_residual (BST.generic_of_tests ⊥ hc ht)
  obtain ⟨g, hden, hinj, hsep, _⟩ := he.nonempty
  let _ := roelcke_no_isolated_points hr hn (g 0)
  obtain ⟨hne, hcount, hprod⟩ := split_first_generator g hinj
  have eq : FreeGroup.lift (g ∘ Nat.succ) =
      (FreeGroup.lift g).comp (FreeGroup.map Nat.succ) := by
    apply FreeGroup.ext_hom
    intro n
    simp [FreeGroup.map.of]
  have hi := FreeGroup.map_injective Nat.succ_injective
  refine ⟨g 0, g ∘ Nat.succ, hne, hcount, dense_tail hden, ?_, ?_, hprod⟩
  · rw [eq]
    exact hinj.comp hi
  · ext x
    constructor
    · rintro ⟨⟨w,rfl⟩, h⟩
      rw [eq, MonoidHom.comp_apply] at h
      have hw : w = 1 := hi ((hsep _ h).trans (map_one _).symm)
      rw [hw, map_one]
      exact rfl
    · rintro rfl
      exact ⟨one_mem _, hc⟩

end Relative

/-- A relation survives deletion of constants exactly when the deletion
map descends to the subgroup generated by the constants and the family. -/
public theorem singular_relations_iff_retraction {G J : Type*} [Group G]
    (D : Subgroup G) (g : J → G) :
    let π := lift D.subtype (FreeGroup.lift g)
    (∀ w, π w = 1 → snd w = 1) ↔
      ∃ ρ : π.range →* FreeGroup J, ∀ w, ρ (π.rangeRestrict w) = snd w := by
  intro π
  constructor
  · intro h
    have hker : π.rangeRestrict.ker ≤ (snd : D ∗ FreeGroup J →* FreeGroup J).ker := by
      rw [MonoidHom.ker_rangeRestrict]
      intro x hx
      exact MonoidHom.mem_ker.mpr (h x (MonoidHom.mem_ker.mp hx))
    obtain ⟨f,hf⟩ := π.rangeRestrict_surjective.hasRightInverse
    exact ⟨π.rangeRestrict.liftOfRightInverse f hf ⟨snd,hker⟩,
      fun w => MonoidHom.liftOfRightInverse_comp_apply _ f hf ⟨snd,hker⟩ w⟩
  · rintro ⟨ρ,hρ⟩ w hw
    have e : π.rangeRestrict w = 1 := Subtype.ext hw
    rw [← hρ, e, map_one]

/-- The trajectory used to motivate the simultaneous tuple construction. -/
public theorem repeated_letter_trajectory {G Ω : Type*} [Group G] [MulAction G Ω]
    (h c d : G) (a b : Ω)
    (h₁ : h • a = b) (h₂ : h • d • a = d • b)
    (h₃ : h • c • d • a = c • d • b) :
    (h * c * h⁻¹ * d * h) • a = c • d • b := by
  have hi : h⁻¹ • d • b = d • a := by rw [← h₂, inv_smul_smul]
  simp only [mul_smul, h₁, hi]
  exact h₃

/-- In the notation of the two corollaries, exhibit the actual retraction
in the subgroup topologies. Its values on the two factors determine it. -/
public theorem retraction_in_subspace_topology {G J : Type*}
    [Group G] [TopologicalSpace G] [T2Space G]
    {D : Subgroup G} {C : Set G} {g : J → G} (hg : BST.Relative D C g) :
    let β := FreeGroup.lift g
    let π := lift D.subtype β
    ∃ r : π.range →* β.range,
      (∀ d : D, r (π.rangeRestrict (inl d)) = 1) ∧
      (∀ x : FreeGroup J, r (π.rangeRestrict (inr x)) = β.rangeRestrict x) ∧
      (D ≠ ⊥ → ¬ Continuous r) := by
  obtain ⟨hd, _, _, ρ, hρ⟩ := hg
  intro β π
  refine ⟨β.rangeRestrict.comp ρ, ?_, ?_, ?_⟩
  · intro d
    rw [MonoidHom.comp_apply, hρ, snd_apply_inl, map_one]
  · intro x
    rw [MonoidHom.comp_apply, hρ, snd_apply_inr]
  · intro hD hc
    apply discontinuous_retraction hD hd ρ hρ
    exact continuous_subtype_val.comp hc

/-- A direct existence statement, including the choice of neighbourhood
and a cyclic subgroup of constants with an embedded free product. -/
public theorem cyclic_free_product_example {G : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    (hr : ∀ V ∈ 𝓝 (1 : G), ∃ F : Finset G, ∀ a : G,
      ∃ u ∈ V, ∃ f ∈ F, ∃ v ∈ V, a = u * f * v)
    (hn : ¬ ∀ V ∈ 𝓝 (1 : G), ∃ F : Finset G, ∀ a : G, ∃ f ∈ F, f⁻¹ * a ∈ V) :
    ∃ U ∈ 𝓝 (1 : G), IsClosed U ∧ (∀ x ∈ U, x⁻¹ ∈ U) ∧
      ∃ (d : G) (a : ℕ → G),
        let D := Subgroup.zpowers d
        let F := (FreeGroup.lift a).range
        D ≠ ⊥ ∧ Countable D ∧ DenseRange a ∧ Function.Injective (FreeGroup.lift a) ∧
        (↑F : Set G) ∩ BST.coreSet U = {1} ∧
        Function.Injective (lift D.subtype F.subtype) ∧ Nonempty ((D ∗ F) ≃* ↥(D ⊔ F)) := by
  obtain ⟨U, hu, hcl, hi, hc, ht, _⟩ := BST.tests hr hn
  obtain ⟨d, a, hnD, hcount, hd, hfree, hsep, hinj⟩ :=
    exists_dense_free_product hr hn hc ht
  refine ⟨U, hu, hcl, ?_, d, a, hnD, hcount, hd, hfree, hsep, hinj,
    generated_is_free_product _ _ hinj⟩
  intro x hx
  exact Set.mem_inv.mp ((congrArg (fun S => x ∈ S) hi).mpr hx)

end MixedIdentities
