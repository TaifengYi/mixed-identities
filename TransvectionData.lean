module

public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.Set.Finite.Basic

namespace BST

/-- The algebraic data needed for the obstruction. The concrete finitary
symplectic group is constructed in Symplectic. -/
public structure TransvectionData (G V : Type*) [Group G] [AddCommGroup V]
    [Module (ZMod 2) V] [MulAction G V] where
  β : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2
  alt : ∀ v, β v v = 0
  nd : ∀ v, v ≠ 0 → ∃ w, β v w = 1
  t : V → G
  act : ∀ v w, t v • w = w + β w v • v
  conj : ∀ (g : G) v, g * t v * g⁻¹ = t (g • v)
  fin : ∀ {s : Set V}, s.Finite → ((Subgroup.closure (t '' s) : Subgroup G) : Set G).Finite
  gen : Subgroup.closure (Set.range t) = ⊤

end BST
