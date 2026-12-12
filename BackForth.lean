module

public import Symplectic

/-!
# Matching tuples of functionals by full symplectic automorphisms

If two lists of functionals attain every pattern on every finite
orthogonal complement, a back-and-forth construction matches the lists.
At each finite stage the partial map extends to a product of transvections.
Only the limit needs to belong to the full group.
-/

namespace BST

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
variable (β : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2)
  (alt : ∀ v, β v v = 0)
  (nd : ∀ v, v ≠ 0 → ∃ w, β v w = 1)
variable {ι : Type*} (P Q : V →ₗ[ZMod 2] (ι → ZMod 2))
  (hP : ∀ s : Finset V, ∀ b : ι → ZMod 2, ∃ v, (∀ u ∈ s, β v u = 0) ∧ P v = b)
  (hQ : ∀ s : Finset V, ∀ b : ι → ZMod 2, ∃ v, (∀ u ∈ s, β v u = 0) ∧ Q v = b)

include nd hQ in
private theorem sp_forward (S : Finset V) (g : finitarySp β alt)
    (hg : ∀ x ∈ S, Q (g • x) = P x) (a : V) :
    ∃ k : finitarySp β alt, (∀ x ∈ S, k • x = g • x) ∧ Q (k • a) = P a := by
  classical
  by_cases ha : Q (g • a) = P a
  · exact ⟨g, fun _ _ => rfl, ha⟩
  have out : ∀ J : Finset V, J ⊆ S → g • a ≠ ∑ i ∈ J, g • i := by
    intro J hJ hx
    have he : a = ∑ i ∈ J, i := by
      apply g.val.injective
      rw [map_sum]
      exact hx
    apply ha
    calc
      Q (g • a) = ∑ i ∈ J, Q (g • i) := by rw [hx, map_sum]
      _ = ∑ i ∈ J, P i := Finset.sum_congr rfl (fun i hi => hg i (hJ hi))
      _ = P a := by rw [← map_sum P (fun i => i), he]
  obtain ⟨u,hu,hau⟩ := sp_separate β nd (fun i => g • i) S (g • a) out
  obtain ⟨v,hv,hQv⟩ := hQ (insert (g • a) (S.image (fun i => g • i)))
    (P a - Q (g • a) - Q u)
  have hav := hv (g • a) (Finset.mem_insert_self _ _)
  rw [sp_symmetric β alt] at hav
  refine ⟨spT β alt (u+v) * g, ?_, ?_⟩
  · intro i hi
    have hvi := hv (g • i) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi))
    rw [sp_symmetric β alt] at hvi
    rw [mul_smul, spT_act, map_add, hu i hi, hvi, add_zero, zero_smul, add_zero]
  · rw [mul_smul, spT_act, map_add (β (g • a)), hau, hav, add_zero, one_smul, map_add, map_add, hQv,
      add_sub_cancel, add_sub_cancel]

private def Matches (S : Finset V) (g : finitarySp β alt) : Prop :=
  (∀ x ∈ S, Q (g • x) = P x) ∧ (∀ x ∈ S, P (g⁻¹ • x) = Q x)

include nd hP hQ in
private theorem sp_both [DecidableEq V] (S : Finset V) (g : finitarySp β alt)
    (hg : Matches β alt P Q S g) (a : V) :
    ∃ k : finitarySp β alt, Matches β alt P Q (insert a S) k ∧
      ∀ x ∈ S, k • x = g • x ∧ k⁻¹ • x = g⁻¹ • x := by
  let D := S ∪ S.image (fun y => g⁻¹ • y)
  have hD (x : V) (hx : x ∈ D) : Q (g • x) = P x := by
    rcases Finset.mem_union.mp hx with h|h
    · exact hg.1 x h
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
    rw [smul_inv_smul, hg.2 y hy]
  obtain ⟨j,hj,hja⟩ := sp_forward β alt nd P Q hQ D g hD a
  let R := (insert a D).image (fun y => j • y)
  have hR (x : V) (hx : x ∈ R) : P (j⁻¹ • x) = Q x := by
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    rw [inv_smul_smul]
    rcases Finset.mem_insert.mp hy with rfl|hy
    · exact hja.symm
    rw [hj y hy, hD y hy]
  obtain ⟨k,hk,hka⟩ := sp_forward β alt nd Q P hP R j⁻¹ hR a
  have he (x : V) (hx : x ∈ insert a D) : k⁻¹ • x = j • x := by
    have h := hk _ (Finset.mem_image_of_mem (fun y => j • y) hx)
    rw [inv_smul_smul] at h
    rw [← h, inv_smul_smul, h]
  have he' (x : V) (hx : x ∈ S) : k⁻¹ • x = g • x := by
    have h : x ∈ D := Finset.mem_union_left _ hx
    rw [he x (Finset.mem_insert_of_mem h), hj x h]
  have hi (x : V) (hx : x ∈ S) : k • x = g⁻¹ • x := by
    have h : g⁻¹ • x ∈ D := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)
    have h' := he _ (Finset.mem_insert_of_mem h)
    rw [hj _ h, smul_inv_smul] at h'
    rw [← h', smul_inv_smul, h']
  refine ⟨k⁻¹, ⟨?_,?_⟩, fun x hx => ⟨he' x hx, by rw [inv_inv, hi x hx]⟩⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · rw [he x (Finset.mem_insert_self _ _), hja]
    rw [he' x hx, hg.1 x hx]
  · intro x hx
    rw [inv_inv]
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact hka
    rw [hi x hx, hg.2 x hx]

include nd hP hQ in
private theorem sp_chain (e : ℕ → V) :
    ∃ g : ℕ → finitarySp β alt, ∀ n i : ℕ, i < n →
      Q (g n • e i) = P (e i) ∧
      g (n+1) • e i = g n • e i ∧ (g (n+1))⁻¹ • e i = (g n)⁻¹ • e i := by
  classical
  let S (n : ℕ) := (Finset.range n).image e
  let State := fun n : ℕ => {g : finitarySp β alt // Matches β alt P Q (S n) g}
  have extend (n : ℕ) (z : State n) :
      ∃ z' : State (n+1), ∀ x ∈ S n,
        z'.val • x = z.val • x ∧ z'.val⁻¹ • x = z.val⁻¹ • x := by
    obtain ⟨g,h1,h2⟩ := sp_both β alt nd P Q hP hQ (S n) z.val z.property (e n)
    have he : S (n+1) = insert (e n) (S n) := by
      unfold S; rw [ Finset.range_add_one, Finset.image_insert]
    exact ⟨⟨g, he.symm ▸ h1⟩,h2⟩
  choose step hstep using extend
  let first : State 0 := ⟨1, by simp [Matches, S]⟩
  let seq : (n : ℕ) → State n := Nat.rec first step
  refine ⟨fun n => (seq n).val, ?_⟩
  intro n i hi
  have hm : e i ∈ S n := Finset.mem_image_of_mem e (Finset.mem_range.mpr hi)
  exact ⟨(seq n).property.1 _ hm, hstep n (seq n) _ hm⟩

include alt nd hP hQ in
/-- A change of symplectic coordinates matching lists of functionals that
remain jointly surjective on every finite orthogonal complement. -/
public theorem sp_back_forth [Countable V] :
    ∃ g : V ≃ₗ[ZMod 2] V, (∀ a b, β (g a) (g b) = β a b) ∧ ∀ a, Q (g a) = P a := by
  classical
  obtain ⟨e,he⟩ := exists_surjective_nat V
  choose idx hi using he
  obtain ⟨g,hg⟩ := sp_chain β alt nd P Q hP hQ e
  let f (x : V) := g (idx x + 1) • x
  let j (x : V) := (g (idx x + 1))⁻¹ • x
  have stab (x : V) (n : ℕ) (hn : idx x < n) :
      g n • x = f x ∧ (g n)⁻¹ • x = j x := by
    induction n, hn using Nat.le_induction with
    | base => exact ⟨rfl,rfl⟩
    | succ k hk ih =>
      have hh := (hg k (idx x) hk).2
      rw [hi] at hh
      exact ⟨hh.1.trans ih.1, hh.2.trans ih.2⟩
  have bij : Function.Bijective f := by
    constructor
    · apply Function.LeftInverse.injective (g := j)
      intro x
      let n := idx x + idx (f x) + 1
      have eq := (stab (f x) n (by unfold n; omega)).2
      rw [← eq, ← (stab x n (by unfold n; omega)).1, inv_smul_smul]
    · apply Function.RightInverse.surjective (g := j)
      intro x
      let n := idx x + idx (j x) + 1
      have eq := (stab (j x) n (by unfold n; omega)).1
      rw [← eq, ← (stab x n (by unfold n; omega)).2, smul_inv_smul]
  let F : V →ₗ[ZMod 2] V := {
    toFun := f
    map_add' := by
      intro x y
      let n := idx x + idx y + idx (x+y) + 1
      rw [← (stab (x+y) n (by unfold n; omega)).1, ← (stab x n (by unfold n; omega)).1,
        ← (stab y n (by unfold n; omega)).1]
      exact map_add (g n).val x y
    map_smul' := by
      intro a x
      let n := idx x + idx (a • x) + 1
      rw [← (stab (a • x) n (by unfold n; omega)).1, ← (stab x n (by unfold n; omega)).1]
      exact map_smul (g n).val a x }
  refine ⟨LinearEquiv.ofBijective F bij, ?_, ?_⟩
  · intro a b
    let n := idx a + idx b + 1
    change β (f a) (f b) = β a b
    rw [← (stab a n (by unfold n; omega)).1, ← (stab b n (by unfold n; omega)).1,
      sp_preserves]
  · intro a
    have e' := (hg (idx a + 1) (idx a) (Nat.lt_succ_self _)).1
    rw [hi] at e'
    exact e'

end BST
