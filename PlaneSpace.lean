module

public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.Algebra.Module.Prod
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Basic.Countable.Basic
public import Mathlib.Logic.Equiv.List

/-!
# A countably infinite symplectic space in characteristic two

Vectors are finitely supported sequences of pairs. Each copy of the plane
has the determinant form, and distinct planes are orthogonal.
-/

@[expose] public section
namespace BST.PlaneSpace

abbrev Plane := ZMod 2 × ZMod 2
abbrev V := ℕ →₀ Plane

instance : Infinite V :=
  Infinite.of_injective (fun i : ℕ => Finsupp.single i ((1,0) : Plane))
    (Finsupp.single_left_injective (by decide))

instance : Countable V := by
  classical
  let c (v : V) := v.support.image (fun i => (i,v i))
  have aux (v w : V) (e : c v = c w) (i : ℕ) (hi : v i ≠ 0) : v i = w i := by
    have hm : (i,v i) ∈ c w :=
      e ▸ (show (i,v i) ∈ c v from Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.mpr hi))
    obtain ⟨j,_,h⟩ := Finset.mem_image.mp hm
    obtain ⟨rfl,hv⟩ := Prod.mk.inj h
    exact hv.symm
  apply Function.Injective.countable (f := c)
  intro v w e
  apply Finsupp.ext
  intro i
  by_cases hv : v i = 0
  · by_cases hw : w i = 0
    · exact hv.trans hw.symm
    exact (aux w v e.symm i hw).symm
  exact aux v w e i hv

/-- On the two-element field the minus sign in the determinant is a plus. -/
def det (a b : Plane) : ZMod 2 := a.1 * b.2 + a.2 * b.1

theorem det_zero (a : Plane) : det a 0 = 0 := by simp [det]

theorem det_add (a b c : Plane) : det a (b+c) = det a b + det a c := by
  simp only [det,Prod.fst_add,Prod.snd_add,mul_add]
  rw [add_add_add_comm]

theorem det_add_left (a b c : Plane) : det (a+b) c = det a c + det b c := by
  simp only [det,Prod.fst_add,Prod.snd_add,add_mul]
  rw [add_add_add_comm]

theorem scalar (a : ZMod 2) : a = 0 ∨ a = 1 :=
  (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) a

noncomputable def row (v : V) : V →ₗ[ZMod 2] ZMod 2 where
  toFun w := w.sum (fun i b => det (v i) b)
  map_add' _ _ := Finsupp.sum_add_index' (fun _ => det_zero _) (fun _ => det_add _)
  map_smul' a w := by
    rcases scalar a with rfl|rfl <;> simp

/-- The orthogonal sum of the plane forms. -/
noncomputable def β : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2 where
  toFun := row
  map_add' v w := by
    apply LinearMap.ext
    intro z
    change z.sum (fun i b => det ((v+w) i) b) =
      z.sum (fun i b => det (v i) b) + z.sum (fun i b => det (w i) b)
    simp only [Finsupp.add_apply,det_add_left]
    exact Finsupp.sum_add
  map_smul' a v := by
    rcases scalar a with rfl|rfl
    · apply LinearMap.ext
      intro z
      simp [row,det]
    · simp

theorem alt (v : V) : β v v = 0 := by
  change v.sum (fun i b => det (v i) b) = 0
  apply Finset.sum_eq_zero
  intro i _
  exact (by decide : ∀ p : Plane, det p p = 0) (v i)

theorem single (v : V) (i : ℕ) (b : Plane) :
    β v (Finsupp.single i b) = det (v i) b :=
  Finsupp.sum_single_index (h := fun j c => det (v j) c) (det_zero _)

theorem nd (v : V) (h : v ≠ 0) : ∃ w, β v w = 1 := by
  obtain ⟨i,hi⟩ := Finsupp.ne_iff.mp h
  have sep : ∀ a : Plane, a ≠ 0 → det a (1,0) = 1 ∨ det a (0,1) = 1 := by decide
  rcases sep (v i) hi with h₁|h₂
  · exact ⟨Finsupp.single i (1,0), (single _ _ _).trans h₁⟩
  · exact ⟨Finsupp.single i (0,1), (single _ _ _).trans h₂⟩

end BST.PlaneSpace
