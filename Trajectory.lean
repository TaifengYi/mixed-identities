module

public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.Data.Finset.Basic

/-!
# Tracking the evaluation of a mixed word

The two projections of the free product record the running product of
constants and the free-group vertex. We induct directly on the free product,
so there is no extra hypothesis that the word has a particular normal form.
The lemma works both for equality of points and for a family of invariant
symmetric approximations to equality.
-/

namespace BST
open Monoid.Coprod

variable {G Ω ι : Type*} [Group G] [MulAction G Ω]

/-- The diagonal and left-invariance laws needed to track errors. -/
public structure Control (G Ω I : Type*) [Group G] [MulAction G Ω] where
  rel : I → Ω → Ω → Prop
  refl : ∀ i x, rel i x x
  symm : ∀ i x y, rel i x y → rel i y x
  act : ∀ i (g : G) x y, rel i x y → rel i (g • x) (g • y)
  shrink : ∀ i, ∃ j, ∀ x y z, rel j x y → rel j y z → rel i x z
  meet : ∀ i j, ∃ k, (∀ x y, rel k x y → rel i x y) ∧ (∀ x y, rel k x y → rel j x y)

/-- Local constraints to be imposed on each generator, including the edges
which the given word may traverse in the reverse direction. -/
@[expose] public def Edges (R : Ω → Ω → Prop) (s : Finset (FreeGroup ι)) (C : Finset G)
    (p : FreeGroup ι → Ω) (g : ι → G) : Prop :=
  ∀ i v, v ∈ s → FreeGroup.of i * v ∈ s → ∀ c ∈ C,
    R (c • p (FreeGroup.of i * v)) (g i • c • p v)

section
variable {I : Type*} (D : Control G Ω I)

/-- For a desired accuracy and a starting coordinate, choose finitely many
vertices and constants and an accuracy sufficient on all the edges. -/
public theorem trajectory (w : G ∗ FreeGroup ι) (c : G) (v : FreeGroup ι) (i : I) :
    ∃ (s : Finset (FreeGroup ι)) (C : Finset G) (j : I),
      ∀ (p : FreeGroup ι → Ω) (g : ι → G), Edges (D.rel j) s C p g →
        D.rel i ((fst w * c) • p (snd w * v))
          (lift (MonoidHom.id G) (FreeGroup.lift g) w • c • p v) := by
  classical
  let works (w : G ∗ FreeGroup ι) := ∀ (c : G) (v : FreeGroup ι) (i : I),
    ∃ (s : Finset (FreeGroup ι)) (C : Finset G) (j : I),
      ∀ (p : FreeGroup ι → Ω) (g : ι → G), Edges (D.rel j) s C p g →
        D.rel i ((fst w * c) • p (snd w * v))
          (lift (MonoidHom.id G) (FreeGroup.lift g) w • c • p v)
  have mul_step (a b : G ∗ FreeGroup ι) (ha : works a) (hb : works b) : works (a * b) := by
    intro d x k
    obtain ⟨l, hl⟩ := D.shrink k
    obtain ⟨s, C, j, ha'⟩ := ha (fst b * d) (snd b * x) l
    obtain ⟨t, E, m, hb'⟩ := hb d x l
    -- Simultaneous refinement at the two accuracies is needed here.
    obtain ⟨r, hr, hr'⟩ := D.meet j m
    refine ⟨s ∪ t, C ∪ E, r, ?_⟩
    intro p g h
    have h₁ := ha' p g (fun z y hy hz e he =>
      hr _ _ (h z y (Finset.mem_union_left _ hy) (Finset.mem_union_left _ hz)
        e (Finset.mem_union_left _ he)))
    have h₂ := hb' p g (fun z y hy hz e he =>
      hr' _ _ (h z y (Finset.mem_union_right _ hy) (Finset.mem_union_right _ hz)
        e (Finset.mem_union_right _ he)))
    rw [map_mul, map_mul, map_mul, mul_assoc, mul_assoc, mul_smul (lift _ _ a)]
    exact hl _ _ _ h₁ (D.act l _ _ _ h₂)
  have all : ∀ z : G ∗ FreeGroup ι, works z := by
    intro z
    refine Monoid.Coprod.induction_on (motive := works) z ?_ ?_ mul_step
    · intro a d x k
      refine ⟨∅, ∅, k, fun p g _ => ?_⟩
      simp only [fst_apply_inl, snd_apply_inl, lift_apply_inl, MonoidHom.id_apply,
        one_mul, mul_smul]
      exact D.refl _ _
    · intro y
      induction y using FreeGroup.induction_on with
      | one =>
        intro d x k
        refine ⟨∅, ∅, k, fun p g _ => ?_⟩
        simp only [map_one, one_mul, one_smul]
        exact D.refl _ _
      | of z =>
        intro d x k
        refine ⟨{x, FreeGroup.of z * x}, {d}, k, fun p g h => ?_⟩
        simp only [fst_apply_inr, snd_apply_inr, lift_apply_inr,
          FreeGroup.lift_apply_of, one_mul]
        exact h z x (by simp) (by simp) d (by simp)
      | inv_of z _ =>
        intro d x k
        let y := (FreeGroup.of z)⁻¹ * x
        have hy : FreeGroup.of z * y = x := mul_inv_cancel_left _ _
        refine ⟨{y,x}, {d}, k, fun p g h => ?_⟩
        have he := h z y (by simp) (by simp [hy]) d (by simp)
        rw [hy] at he
        have hi := D.act k (g z)⁻¹ _ _ (D.symm k _ _ he)
        rw [inv_smul_smul] at hi
        simpa only [fst_apply_inr, snd_apply_inr, lift_apply_inr, map_inv,
          FreeGroup.lift_apply_of, inv_one, one_mul] using hi
      | mul x y hx hy =>
        rw [map_mul]
        exact mul_step _ _ hx hy
  exact all w c v i

end

/-- Replace each generator by a specified constant times that generator. -/
@[expose] public def shift (b : ι → G) : (G ∗ FreeGroup ι) →* (G ∗ FreeGroup ι) :=
  lift inl (FreeGroup.lift fun i => inl (b i) * inr (FreeGroup.of i))

public theorem shift_snd (b : ι → G) (w : G ∗ FreeGroup ι) : snd (shift b w) = snd w := by
  suffices h : snd.comp (shift b) = snd from DFunLike.congr_fun h w
  apply Monoid.Coprod.hom_ext
  · apply MonoidHom.ext
    intro x
    simp [shift]
  · apply FreeGroup.ext_hom
    intro x
    simp [shift]

public theorem shift_eval (b g : ι → G) (w : G ∗ FreeGroup ι) :
    lift (MonoidHom.id G) (FreeGroup.lift g) (shift b w) =
      lift (MonoidHom.id G) (FreeGroup.lift fun i => b i * g i) w := by
  suffices h : (lift (MonoidHom.id G) (FreeGroup.lift g)).comp (shift b) =
      lift (MonoidHom.id G) (FreeGroup.lift fun i => b i * g i) from DFunLike.congr_fun h w
  apply Monoid.Coprod.hom_ext
  · apply MonoidHom.ext
    intro x
    simp [shift]
  · apply FreeGroup.ext_hom
    intro x
    simp [shift]

end BST
