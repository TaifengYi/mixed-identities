module

public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.Data.Set.Finite.Basic

/-!
# Properties of the simple geometry used in the transvection argument

These are consequences of the hypotheses in Marimon and Pinsker, Theorem 3.8.
The derivation in `MPGeometry` allows loops and parallel points in the input.
-/

namespace BST

/-- A collection of consequences of the geometric hypotheses after
simplification. Only these properties enter the group-theoretic argument. -/
public structure SimpleMP (G X : Type*) [Group G] [MulAction G X] where
  cl : Set X → Set X
  mono : Monotone cl
  ext : ∀ A : Set X, A ⊆ cl A
  idem : ∀ A : Set X, cl (cl A) = cl A
  exchange : ∀ {A : Set X} {x y : X}, x ∈ cl (insert y A) → x ∉ cl A → y ∈ cl (insert x A)
  single : ∀ x : X, cl {x} = {x}
  empty : cl ∅ = ∅
  infinite : ∀ {A : Set X}, A.Finite → ∃ y, y ∉ cl A
  equivariant : ∀ (g : G) {A : Set X} {x : X}, x ∈ cl A → g • x ∈ cl ((g • ·) '' A)
  line : ∀ {a b x y : X}, x ∈ cl {a,b} → y ∈ cl {a,b} → x ≠ y → cl {x,y} = cl {a,b}
  move : ∀ {B : Set X} {a : X}, B.Finite → a ∉ cl B →
    ∀ {S : Set G}, S.Finite →
      ∃ h : G, (∀ b ∈ B, h • b = b) ∧
        ∀ i ∈ S, ∀ j ∈ S, i • (h • a) ≠ j • (h • a) →
          i • (h • a) ∉ cl (insert (j • (h • a)) B)
  escape : ∀ {B : Set X} {a : X}, B.Finite → a ∉ cl B →
    ∀ {C : Set X}, C.Finite → ∃ h : G, (∀ b ∈ B, h • b = b) ∧ h • a ∉ cl C

end BST
