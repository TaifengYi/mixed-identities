module

public import Symplectic
public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Data.Fintype.Pigeonhole

/-!
# Simplicity of the finitary symplectic group over the two-element field

The proof is internal to the infinite group. Any quotient killing a nonidentity
element identifies two different transvections, hence all transvections along
nonzero vectors. A relation on a three-dimensional totally isotropic space
then forces their common image to be trivial.
-/

namespace BST

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
variable (β : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2)
  (alt : ∀ v, β v v = 0)
  (nd : ∀ v, v ≠ 0 → ∃ w, β v w = 1)

omit [Module (ZMod 2) V] in
private theorem sp_bool_rel {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) (hne : x ≠ y)
    (i : Bool) (J : Finset Bool) :
    let p : Bool → V := fun b => if b then y else x
    (p i = ∑ j ∈ J, p j) ↔ J = {i} := by
  have hc : ∀ S : Finset Bool, S = ∅ ∨ S = {false} ∨ S = {true} ∨
      S = {false, true} := by decide
  rcases hc J with rfl|rfl|rfl|rfl <;> cases i <;>
    simp [hx, hy, hne, Ne.symm hne]
  decide

include nd in
private theorem sp_pair {a b x y : V}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y)
    (he : β a b = β x y) :
    ∃ g : finitarySp β alt, g • a = x ∧ g • b = y := by
  let p : Bool → V := fun i => if i then b else a
  let q : Bool → V := fun i => if i then y else x
  have rel : ∀ i J, (p i = ∑ j ∈ J, p j) ↔ (q i = ∑ j ∈ J, q j) :=
    fun i J => (sp_bool_rel ha hb hab i J).trans (sp_bool_rel hx hy hxy i J).symm
  have pair : ∀ i j, β (p i) (p j) = β (q i) (q j) := by
    intro i j
    cases i <;> cases j <;> simp [p,q,alt,he,sp_symmetric β alt b a,sp_symmetric β alt y x]
  obtain ⟨g,hg⟩ := sp_match β alt nd p q rel pair Finset.univ
  exact ⟨g,hg false (Finset.mem_univ _),hg true (Finset.mem_univ _)⟩

/-- Common orthogonal vectors can avoid an arbitrary finite set. -/
private theorem sp_orth_avoid [Infinite V] (x y : V) (s : Finset V) :
    ∃ z, β x z = 0 ∧ β y z = 0 ∧ z ∉ s := by
  classical
  let f := fun u => (β x u, β y u)
  obtain ⟨p, hp⟩ := Finite.exists_infinite_fiber f
  have inf : (f ⁻¹' {p}).Infinite := Set.infinite_coe_iff.mp hp
  obtain ⟨u,hu⟩ := inf.nonempty
  obtain ⟨v,hv,hn⟩ := inf.exists_notMem_finset (s.image (u + ·))
  have eq : f u = f v := Eq.trans (show f u = p from hu) (Eq.symm hv)
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj eq
  refine ⟨u+v, by rw [map_add, h₁, sp_twice], by rw [map_add, h₂, sp_twice], ?_⟩
  intro h
  exact hn (Finset.mem_image.mpr ⟨_, h, sp_cancel u v⟩)

include nd alt in
/-- Both graphs on nonzero vectors, adjacency by pairing 0 or by
pairing 1, have diameter at most two. -/
private theorem sp_bridge [Infinite V] (x y : V) (hx : x ≠ 0) (hy : y ≠ 0) (c : ZMod 2) :
    ∃ z, z ≠ 0 ∧ x ≠ z ∧ y ≠ z ∧ β x z = c ∧ β y z = c := by
  classical
  rcases sp_either c with rfl|rfl
  · obtain ⟨z,h₁,h₂,hn⟩ := sp_orth_avoid β x y {0,x,y}
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    exact ⟨z, hn.1, Ne.symm hn.2.1, Ne.symm hn.2.2, h₁,h₂⟩
  · obtain ⟨z,h₁,h₂⟩ : ∃ z, β x z = 1 ∧ β y z = 1 := by
      obtain ⟨u,hu⟩ := nd x hx
      obtain ⟨v,hv⟩ := nd y hy
      rcases sp_either (β y u) with h|h
      · rcases sp_either (β x v) with k|k
        · exact ⟨u+v, by rw [map_add,hu,k,add_zero], by rw [map_add,h,hv,zero_add]⟩
        · exact ⟨v,k,hv⟩
      · exact ⟨u,hu,h⟩
    have hn : (0 : ZMod 2) ≠ 1 := by decide
    exact ⟨z, fun e => hn (by simpa only [e,map_zero] using h₁),
      fun e => hn (by simpa only [e,alt] using h₁),
      fun e => hn (by simpa only [e,alt] using h₂), h₁,h₂⟩

include nd in
private theorem sp_quotient_constant [Infinite V] {Q : Type*} [Group Q]
    (π : finitarySp β alt →* Q) {g : finitarySp β alt} (hg : g ≠ 1) (hker : π g = 1)
    (x y : V) (hx : x ≠ 0) (hy : y ≠ 0) :
    π (spT β alt x) = π (spT β alt y) := by
  obtain ⟨a,ha⟩ : ∃ a : V, g • a ≠ a := by
    by_contra! he
    exact hg (Subtype.ext (LinearEquiv.ext he))
  let b := g • a
  have ha₀ : a ≠ 0 := fun h => ha (by rw [h]; exact map_zero g.val)
  have hb₀ : b ≠ 0 := fun h => ha₀ (g.val.injective (h.trans (map_zero g.val).symm))
  have eq : π (spT β alt a) = π (spT β alt b) := by
    rw [show b = g • a from rfl, ← spT_conj, map_mul, map_mul, map_inv, hker]
    simp
  have same (u v : V) (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v)
      (he : β u v = β a b) : π (spT β alt u) = π (spT β alt v) := by
    obtain ⟨k, rfl, rfl⟩ := sp_pair β alt nd ha₀ hb₀ (Ne.symm ha) hu hv huv he.symm
    rw [← spT_conj, ← spT_conj, map_mul, map_mul, map_mul, map_mul, eq]
  obtain ⟨z,hz,hxz,hyz,h₁,h₂⟩ := sp_bridge β alt nd x y hx hy (β a b)
  exact (same x z hx hz hxz h₁).trans (same y z hy hz hyz h₂).symm

private noncomputable def shear (a b : V) : finitarySp β alt :=
  spT β alt (a+b) * (spT β alt b * spT β alt a)

private theorem shear_act (a b x : V) (hab : β a b = 0) :
    shear β alt a b • x = x + β x b • a + β x a • b := by
  have hba := (sp_symmetric β alt b a).trans hab
  unfold shear
  simp only [mul_smul, spT_act, map_add, LinearMap.add_apply, map_smul,
    LinearMap.smul_apply, hab, hba, alt, smul_zero, add_zero]
  simp only [add_smul, smul_add]
  calc
    _ = (x + β x b • a + β x a • b) + (β x a • a + β x a • a) +
        (β x b • b + β x b • b) := by simp only [add_assoc, add_comm, add_left_comm]
    _ = _ := by rw [sp_twice, sp_twice, add_zero, add_zero]

private theorem shear_add (a b c : V) (hab : β a b = 0) (hac : β a c = 0)
    (hbc : β b c = 0) :
    shear β alt a (b+c) = shear β alt a b * shear β alt a c := by
  have hca := (sp_symmetric β alt c a).trans hac
  have hcb := (sp_symmetric β alt c b).trans hbc
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  change shear β alt a (b+c) • x = (shear β alt a b * shear β alt a c) • x
  rw [mul_smul, shear_act β alt a (b+c) x (by rw [map_add, hab, hac, add_zero]),
    shear_act β alt a b _ hab, shear_act β alt a c _ hac]
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
    hab, hca, hcb, alt, smul_zero, add_zero, smul_add, add_smul]
  simp only [add_assoc, add_comm, add_left_comm]

private theorem sp_add_ne_zero {x y : V} (hne : x ≠ y) : x+y ≠ 0 := by
  intro h
  exact hne (add_left_cancel ((sp_twice x).trans h.symm))

private theorem sp_constant_trivial [Infinite V] {Q : Type*} [Group Q]
    (π : finitarySp β alt →* Q)
    (h : ∀ x y, x ≠ 0 → y ≠ 0 → π (spT β alt x) = π (spT β alt y))
    (a : V) (ha : a ≠ 0) : π (spT β alt a) = 1 := by
  classical
  obtain ⟨b,hab,_,hb⟩ := sp_orth_avoid β a a {0,a}
  obtain ⟨c,hac,hbc,hc⟩ := sp_orth_avoid β a b {0,a,b,a+b}
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb hc
  let t := π (spT β alt a)
  have hs : t * t = 1 := by
    unfold t
    rw [← map_mul]
    nth_rw 1 [← spT_inverse β alt a]
    rw [inv_mul_cancel, map_one]
  have he (v : V) (hv : v ≠ 0) (han : a ≠ v) : π (shear β alt a v) = t := by
    rw [shear, map_mul, map_mul, h (a+v) a (sp_add_ne_zero han) ha, h v a hv ha, hs, mul_one]
  have h₁ := sp_add_ne_zero (Ne.symm hc.2.2.1)
  have h₂ : a ≠ b + c := fun e => hc.2.2.2 (by rw [e,add_comm b c,add_assoc,
    sp_twice,add_zero])
  have e := congrArg π (shear_add β alt a b c hab hac hbc)
  rw [map_mul, he b hb.1 (Ne.symm hb.2), he c hc.1 (Ne.symm hc.2.1),
    he (b+c) h₁ h₂, hs] at e
  exact e

include nd in
/-- The finitary symplectic group of any infinite nondegenerate
alternating space over the two-element field is simple. -/
public theorem finitarySp_simple [Infinite V] : IsSimpleGroup (finitarySp β alt) := by
  have hnt : Nontrivial (finitarySp β alt) := by
    obtain ⟨a, ha⟩ := exists_ne (0 : V)
    obtain ⟨u, hu⟩ := nd a ha
    apply (nontrivial_iff_exists_ne 1).mpr
    refine ⟨spT β alt a, ?_⟩
    intro bad
    have h : spT β alt a • u = u := by rw [bad, one_smul]
    rw [spT_act, sp_symmetric β alt u a, hu, one_smul] at h
    exact ha (add_left_cancel (h.trans (add_zero u).symm))
  refine IsSimpleGroup.mk ?_
  intro H hH
  by_cases h : H = ⊥
  · exact Or.inl h
  right
  let _ := H.nontrivial_iff_ne_bot.mpr h
  obtain ⟨g, hg⟩ := exists_ne (1 : H)
  let π := QuotientGroup.mk' H
  have hker : π g = 1 := (QuotientGroup.eq_one_iff _).mpr g.property
  have hne : g.val ≠ 1 := fun e => hg (Subtype.ext e)
  have same := sp_quotient_constant β alt nd π hne hker
  apply top_unique
  rw [← spT_gen]
  apply (Subgroup.closure_le H).mpr
  rintro _ ⟨v,rfl⟩
  by_cases hv : v = 0
  · have he : spT β alt v = 1 := by
      apply Subtype.ext
      apply LinearEquiv.ext
      intro x
      change spT β alt v • x = x
      rw [spT_act, hv, smul_zero, add_zero]
    rw [he]
    exact H.one_mem
  exact (QuotientGroup.eq_one_iff _).mp (sp_constant_trivial β alt π same v hv)

end BST
