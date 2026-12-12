module

public import FullSp
public import PlaneSpace

/-!
# Three descriptions of the finitary group

In a binary symplectic space, an isometry is a product of transvections
exactly if the image of its difference from the identity is finite. For
the standard sum of planes, this means fixing every plane after a finite
initial segment pointwise.
-/

namespace BST
section
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
variable (β : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2) (alt : ∀ v, β v v = 0)
  (nd : ∀ v, v ≠ 0 → ∃ w, β v w = 1)

include nd in
private theorem sp_common {a b : V} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ w, β a w = 1 ∧ β b w = 1 := by
  obtain ⟨u,hu⟩ := nd a ha
  obtain ⟨v,hv⟩ := nd b hb
  rcases sp_either (β b u) with h | h
  · rcases sp_either (β a v) with k | k
    · exact ⟨u+v, by rw [map_add, hu, k, add_zero], by rw [map_add, h, hv, zero_add]⟩
    exact ⟨v,k,hv⟩
  exact ⟨u,hu,h⟩

private theorem sp_nonzero {a b : V} (h : a ≠ b) : a + b ≠ 0 := by
  intro e
  exact h (add_right_cancel (e.trans (sp_twice b).symm))

include nd in
/-- Correct g at x while preserving every vector already fixed by g.
All transvection directions used lie in the image of g minus the identity. -/
private theorem sp_correct (g : fullSp β) (x : V) :
    ∃ k : finitarySp β alt, k.val (g.val x) = x ∧
      ∀ y, g.val y = y → k.val y = y := by
  by_cases h : g.val x = x
  · exact ⟨1,h,fun _ _ => rfl⟩
  have h₀ : g.val.symm x ≠ x := by
    intro he
    exact h ((congrArg g.val he.symm).trans (g.val.apply_symm_apply x))
  have fix (y z : V) (hy : g.val y = y) : β y (g.val z + z) = 0 := by
    have hv := g.property y z
    rw [hy] at hv
    rw [map_add, hv, sp_twice]
  have fixed (y u : V) (hu : β y u = 0) : (spT β alt u).val y = y := by
    change y + β y u • u = y
    rw [hu, zero_smul, add_zero]
  have send (a b : V) (he : β a b = 1) : (spT β alt (a+b)).val a = b := by
    change a + β a (a+b) • (a+b) = b
    rw [map_add, alt, zero_add, he, one_smul, sp_cancel]
  rcases sp_either (β (g.val x) x) with h1 | h1
  · obtain ⟨w,hw,hw'⟩ := sp_common β nd (sp_nonzero h₀) (sp_nonzero h)
    let u := g.val w + w
    have hx : β x u = 1 := by
      have he := g.property (g.val.symm x) w
      rw [LinearEquiv.apply_symm_apply] at he
      rw [map_add β, LinearMap.add_apply] at hw
      unfold u
      rw [map_add, he, hw]
    have hx' : β (g.val x) u = 1 := by
      rw [map_add β, LinearMap.add_apply, add_comm] at hw'
      unfold u
      rw [map_add, g.property x w, hw']
    have h2 : β (g.val x + u) x = 1 := by
      rw [map_add β, LinearMap.add_apply, h1, zero_add, sp_symmetric β alt u x, hx]
    refine ⟨spT β alt (g.val x + u + x) * spT β alt u, ?_, ?_⟩
    · change (spT β alt (g.val x + u + x)).val (g.val x + β (g.val x) u • u) = x
      rw [hx', one_smul, send _ _ h2]
    · intro y hy
      change (spT β alt (g.val x + u + x)).val ((spT β alt u).val y) = y
      rw [fixed y u (fix y w hy), add_right_comm]
      exact fixed y _ (by rw [map_add, fix y x hy, fix y w hy, add_zero])
  · exact ⟨spT β alt (g.val x + x), send _ _ h1, fun y hy => fixed y _ (fix y x hy)⟩

include nd in
private theorem sp_correct_finset (S : Finset V) (g : fullSp β) :
    ∃ k : finitarySp β alt, (∀ y ∈ S, k.val (g.val y) = y) ∧
      ∀ y, g.val y = y → k.val y = y := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, by simp, fun _ _ => rfl⟩
  | insert x S _ ih =>
    obtain ⟨k,hk,hold⟩ := ih
    let g' := Subgroup.inclusion (sp_le_full β alt) k * g
    obtain ⟨j,hj,hj'⟩ := sp_correct β alt nd g' x
    refine ⟨j*k, ?_, ?_⟩
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl|hy
      · exact hj
      change j.val (k.val (g.val y)) = y
      rw [hk y hy, hj' y (hk y hy)]
    · intro y hy
      change j.val (k.val y) = y
      rw [hold y hy]
      exact hj' y (show k.val (g.val y) = y by rw [hy, hold y hy])

private theorem sp_finite_image {g : V ≃ₗ[ZMod 2] V} (h : g ∈ finitarySp β alt) :
    (Set.range fun x => g x + x).Finite := by
  induction h using Subgroup.closure_induction with
  | mem _ h =>
    obtain ⟨v,rfl⟩ := h
    apply (Set.finite_range (fun r : ZMod 2 => r • v)).subset
    rintro _ ⟨x,rfl⟩
    exact ⟨β x v, by dsimp only; rw [tv_apply, add_right_comm, sp_twice, zero_add]⟩
  | one =>
    apply (Set.finite_singleton (0 : V)).subset
    rintro _ ⟨x,rfl⟩
    exact sp_twice x
  | mul g h _ _ hg hh =>
    let sg := Set.range (fun x => g x + x)
    let sh := Set.range (fun x => h x + x)
    let _ := hg.fintype
    let _ := hh.fintype
    apply (Set.finite_range (fun a : sg × sh => a.1.val + a.2.val)).subset
    rintro _ ⟨x,rfl⟩
    exact ⟨(⟨_,h x,rfl⟩,⟨_,x,rfl⟩), by
      simp only [mul_apply_eq_comp, add_assoc, sp_cancel]⟩
  | inv g _ hg =>
    apply hg.subset
    rintro _ ⟨x,rfl⟩
    exact ⟨g.symm x, by dsimp only; rw [LinearEquiv.apply_symm_apply, add_comm]; rfl⟩

include nd in
public theorem mem_finitary_iff (g : fullSp β) :
    g.val ∈ finitarySp β alt ↔ (Set.range fun x => g.val x + x).Finite := by
  classical
  refine ⟨sp_finite_image β alt, ?_⟩
  intro hf
  let D := Set.range (fun x => g.val x + x)
  have rep (a : D) : ∃ x, g.val x + x = a.val := a.property
  choose s hs using rep
  have hS := @Set.finite_range _ _ s hf.to_subtype
  obtain ⟨k,hk,hfix⟩ := sp_correct_finset β alt nd hS.toFinset g
  have he : k.val * g.val = 1 := by
    apply LinearEquiv.ext
    intro x
    let a : D := ⟨_,x,rfl⟩
    have e : g.val (s a) + s a = g.val x + x := hs a
    have hf' : g.val (x + s a) = x + s a := by
      rw [map_add]
      apply add_right_cancel (b := s a)
      rw [add_assoc, e, sp_cancel, add_assoc, sp_twice, add_zero]
    have eq := hfix _ hf'
    rw [← hf', map_add, map_add, hk _ (hS.mem_toFinset.mpr ⟨a,rfl⟩), ← map_add g.val, hf'] at eq
    exact add_right_cancel eq
  have hmem : k.val⁻¹ ∈ finitarySp β alt := Subgroup.inv_mem _ k.property
  rw [inv_eq_of_mul_eq_one_right he] at hmem
  exact hmem

end

namespace PlaneSpace

private theorem tail_zero (g : fullSp β) (i : ℕ) :
    (∀ p : Plane, g.val (Finsupp.single i p) = Finsupp.single i p) ↔
      ∀ y ∈ Set.range (fun x => g.val x + x), y i = 0 := by
  constructor
  · intro h y hy
    obtain ⟨x,rfl⟩ := hy
    have z (p : Plane) : det ((g.val x+x) i) p = 0 := by
      have hg := g.property x (Finsupp.single i p)
      rw [h] at hg
      rw [← single, map_add β, LinearMap.add_apply, hg, sp_twice]
    exact (by decide : ∀ q : Plane, det q (1,0) = 0 → det q (0,1) = 0 → q = 0)
      _ (z _) (z _)
  · intro h p
    by_contra hn
    let a := Finsupp.single i p
    obtain ⟨w,hw⟩ := nd _ (sp_nonzero hn)
    have hz : (w + g.val.symm w) i = 0 := h _ ⟨g.val.symm w, by
      dsimp only
      rw [LinearEquiv.apply_symm_apply]⟩
    have hx := g.property a (g.val.symm w)
    rw [LinearEquiv.apply_symm_apply] at hx
    change β (g.val a + a) w = 1 at hw
    rw [map_add β, LinearMap.add_apply, hx, add_comm, ← map_add, sp_symmetric β alt] at hw
    unfold a at hw
    rw [single, hz] at hw
    exact (by decide : (0 : ZMod 2) ≠ 1) (by simpa [det] using hw)

/-- In the concrete space, the transvection subgroup is exactly the
union of the finite symplectic groups supported on initial planes. -/
public theorem mem_finitary_iff_tail (g : fullSp β) :
    g.val ∈ finitarySp β alt ↔
      ∃ n : ℕ, ∀ i ≥ n, ∀ p : Plane, g.val (Finsupp.single i p) = Finsupp.single i p := by
  classical
  rw [mem_finitary_iff β alt nd]
  constructor
  · intro hf
    obtain ⟨n,hn⟩ := Finset.exists_nat_subset_range (hf.toFinset.biUnion Finsupp.support)
    refine ⟨n,fun i hi => (tail_zero g i).mpr ?_⟩
    intro y hy
    by_contra hny
    have him := Finset.mem_biUnion.mpr
      ⟨y,hf.mem_toFinset.mpr hy,Finsupp.mem_support_iff.mpr hny⟩
    exact (Nat.not_lt_of_le hi) (Finset.mem_range.mp (hn him))
  · rintro ⟨n,hn⟩
    let restrict (v : V) (i : Fin n) : Plane := v i
    refine Set.Finite.of_injOn (f := restrict) (fun _ _ => Set.mem_univ _) ?_ Set.finite_univ
    intro x hx y hy hxy
    apply Finsupp.ext
    intro i
    by_cases hi : i < n
    · exact congrFun hxy ⟨i,hi⟩
    · have h := (tail_zero g i).mp (hn i (Nat.le_of_not_lt hi))
      exact (h x hx).trans (h y hy).symm

end PlaneSpace
end BST
