module

public import Realize

/-!
# Oligomorphic actions

We allow the constants of the word to be arbitrary permutations, even
outside the given action. Prescribing the values of each substitution on
a finite set gives a basic open box in the pointwise topology.
-/

namespace BST
open Monoid.Coprod Filter

variable {G Ω ι : Type*} [Group G] [MulAction G Ω] [Finite ι]

private def exactControl (H Y : Type*) [Group H] [MulAction H Y] : Control H Y Unit where
  rel _ := Eq
  refl _ _ := rfl
  symm _ _ _ := Eq.symm
  act _ g _ _ e := congrArg (g • ·) e
  shrink _ := ⟨(), fun _ _ _ => Eq.trans⟩
  meet _ _ := ⟨(), fun _ _ => id, fun _ _ => id⟩

/-- An oligomorphic action admits a witness to any regular word, satisfying
arbitrary consistent finite restrictions on the variables and avoiding a
finite, point-dependent forbidden set at some point of any infinite set. -/
public theorem word_avoidance
    (hG : ∀ n : ℕ, Finite (Quotient (MulAction.orbitRel G (Fin n → Ω))))
    (w : Equiv.Perm Ω ∗ FreeGroup ι) (hw : snd w ≠ 1)
    (b : ι → G) (P : Finset Ω) (A : Set Ω) (hA : A.Infinite)
    (E : Ω → Set Ω) (hE : ∀ a ∈ A, (E a).Finite) :
    ∃ (g : ι → G) (a : Ω), a ∈ A ∧ (∀ i, ∀ x ∈ P, g i • x = b i • x) ∧
      lift (MonoidHom.id (Equiv.Perm Ω))
        (FreeGroup.lift (fun i => MulAction.toPerm (g i))) w a ∉ E a := by
  classical
  let ρ := MulAction.toPermHom G Ω
  let z := shift (fun i => ρ (b i)) w
  have hz : snd z ≠ 1 := by rwa [show snd z = snd w from shift_snd _ w]
  let _ : Infinite A := hA.to_subtype
  let u := hyperfilter A
  let d : A := Classical.arbitrary A
  let ok := fun t : Equiv.Perm Ω => ∃ g : G, (∀ x ∈ P, g • x = x) ∧ ρ g = t
  let R := fun x y : A => fst z y.val ∉ E x.val
  have hR : ∀ᶠ x in u, ∀ᶠ y in u, R x y := by
    apply Eventually.of_forall
    intro x
    have inj : Function.Injective (fun y : A => fst z y.val) :=
      (fst z).injective.comp Subtype.val_injective
    exact ((hE x.val x.property).preimage inj.injOn).compl_mem_hyperfilter
  have ex := realize (exactControl (Equiv.Perm Ω) Ω) z hz () u d Subtype.val ok
  have ea : ∃ (t : ι → Equiv.Perm Ω) (x y : A), (∀ i, ok (t i)) ∧ R x y ∧
      fst z y.val = lift (MonoidHom.id _) (FreeGroup.lift t) z x.val := by
    refine ex ?_ R hR
    intro _ C l a t hl ha ht
    let B := fun (x : A) (c : ↥C) => c.val x.val
    apply (transport hG u d B P hl ha t ht).mono
    rintro p ⟨g, hfix, hg⟩
    exact ⟨ρ g, ⟨g,hfix,rfl⟩, fun v hv c hc => (hg v hv ⟨c,hc⟩).symm⟩
  obtain ⟨t,x,y,ht,hxy,hval⟩ := ea
  choose g hfix hg using ht
  refine ⟨fun i => b i * g i, x.val, x.property, ?_, ?_⟩
  · intro i a ha
    rw [mul_smul, hfix i a ha]
  · have et : (fun i => MulAction.toPerm (b i * g i)) =
        (fun i => ρ (b i) * t i) := by
      funext i
      change ρ (b i * g i) = _
      rw [map_mul, hg]
    rw [et, ← shift_eval]
    exact hval ▸ hxy

/-- The projection of any identity to the free factor is trivial.
The action need not be faithful, closed or countable. -/
public theorem singular
    [Infinite Ω]
    (hG : ∀ n : ℕ, Finite (Quotient (MulAction.orbitRel G (Fin n → Ω))))
    (w : G ∗ FreeGroup ι)
    (hid : ∀ g : ι → G, lift (MonoidHom.id G) (FreeGroup.lift g) w = 1) :
    snd w = 1 := by
  classical
  let ρ := MulAction.toPermHom G Ω
  let φ := Monoid.Coprod.map ρ (MonoidHom.id (FreeGroup ι))
  have e : snd.comp φ = snd := by
    apply Monoid.Coprod.hom_ext
    · apply MonoidHom.ext
      intro x
      simp [φ]
    · apply MonoidHom.ext
      intro x
      simp [φ]
  by_contra h
  have hw : snd (φ w) ≠ 1 := fun bad => h ((DFunLike.congr_fun e w).symm.trans bad)
  obtain ⟨g,a,_,_,hm⟩ := word_avoidance hG (φ w) hw (fun _ => 1) ∅ Set.univ
    Set.infinite_univ (fun a => {a}) (fun a _ => Set.finite_singleton a)
  have eval :
      (lift (MonoidHom.id (Equiv.Perm Ω)) (FreeGroup.lift (fun i => MulAction.toPerm (g i)))).comp φ =
        ρ.comp (lift (MonoidHom.id G) (FreeGroup.lift g)) := by
    apply Monoid.Coprod.hom_ext
    · apply MonoidHom.ext
      intro x
      simp [φ]
    · apply FreeGroup.ext_hom
      intro i
      simp [φ, ρ]
  have ev := DFunLike.congr_fun eval w
  simp only [MonoidHom.comp_apply, hid g, map_one] at ev
  apply hm
  rw [ev]
  rfl

end BST
