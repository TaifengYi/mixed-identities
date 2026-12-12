module

public import Examples
public import MPGeometry

/-!
# Geometric hypotheses for the actions in Section 1

The symmetric group on ℕ has the required geometry on points, but not
on edges. The action preserving the partition into pairs has the geometry
whose closed sets are unions of pairs.
-/

@[expose] public section
namespace MixedIdentities.Examples

open BST Equiv

private theorem geometry_of_acl {G X : Type*} [Group G] [MulAction G X] [Infinite X]
    (h : ∀ {s : Set X}, s.Finite → acl G s = s) : Nonempty (MPGeometry G X) := by
  refine ⟨MPGeometry.of_no_algebraicity G X ?_⟩
  intro s a hs ha hf
  exact ha ((h hs).subset hf)

/-- A second action of the same group works even though the edge action fails. -/
theorem sym_geometry : Nonempty (MPGeometry (Perm ℕ) ℕ) :=
  geometry_of_acl (fun hs => sym_acl hs)

theorem Rationals.geometry : Nonempty (MPGeometry Rationals.group ℚ) :=
  let _ : Infinite ℚ := Infinite.of_injective _ Nat.cast_injective
  geometry_of_acl (fun hs => Rationals.acl_eq hs)

/-- No closure on the set of edges can meet all the geometric hypotheses. -/
theorem Edge.no_geometry : ¬ Nonempty (MPGeometry (Perm ℕ) Edge) := by
  rintro ⟨M⟩
  have span := Edge.two_edges_span M.cl M.ext M.mono M.idem
    (fun p s d hd => (M.invariant p s).subset ⟨d,hd,rfl⟩)
    (fun _ _ _ => M.exchange)
    (fun _ hs _ h => M.finite_orbit_mem hs h)
  obtain ⟨d,hd⟩ := M.infinite
    ((Set.finite_singleton (Edge.edge 1 3 (by decide))).insert (Edge.edge 1 2 (by decide)))
  exact hd (span.symm.subset (Set.mem_univ d))

namespace Blocks

/-- The union of the two-element blocks meeting a point set. -/
def saturation (A : Set (ℕ × Bool)) : Set (ℕ × Bool) :=
  {x | ∃ y ∈ A, y.1 = x.1}

private theorem finite_saturation {A : Set (ℕ × Bool)} (h : A.Finite) : (saturation A).Finite := by
  let _ := h.to_subtype
  let _ := Fintype.ofFinite ↥A
  let f (p : A × Bool) := (p.1.val.1,p.2)
  refine (Set.finite_range f).subset ?_
  rintro x ⟨y,hy,e⟩
  exact ⟨(⟨y,hy⟩,x.2), Prod.ext e rfl⟩

private theorem saturation_ext (A : Set (ℕ × Bool)) : A ⊆ saturation A :=
  fun x hx => ⟨x,hx,rfl⟩

private theorem saturation_modular {A B C D : Set (ℕ × Bool)} (hbc : B ⊆ C) (hcd : C ⊆ D)
    (h : MPIndependent saturation A D B) : MPIndependent saturation A D C := by
  refine Set.eq_of_subset_of_subset ?_ ?_
  · rintro x ⟨⟨a,ha,ea⟩,⟨d,hd,ed⟩⟩
    rcases ha with ha|hc
    · have hm : x ∈ saturation B := h.subset
        ⟨⟨a,.inl ha,ea⟩,⟨d,.inl (hd.elim id (fun e => hcd e)),ed⟩⟩
      obtain ⟨b,hb,e⟩ := hm
      exact ⟨b,hbc hb,e⟩
    · exact ⟨a,hc,ea⟩
  · rintro _ ⟨a,ha,e⟩
    exact ⟨⟨a,.inr ha,e⟩,⟨a,.inr ha,e⟩⟩

/-- The stabilizer has infinite orbit on a fresh block, so one can avoid
the finitely many inverse images of all forbidden blocks at once. -/
theorem higher : HigherNeumann group saturation := by
  intro B a hB hi C hC S hS
  have ha : a ∉ acl group B := by
    rw [acl_eq hB]
    intro hm
    obtain ⟨z,hz,_⟩ := hi.subset (show a ∈ saturation {a} ∩ saturation B from
      ⟨saturation_ext _ (Set.mem_singleton _),hm⟩)
    exact hz
  have hor : (fixedOrbit group B a).Infinite := ha
  have hf := hS.biUnion (fun g _ =>
    (finite_saturation hC).image (fun z => g⁻¹ • z))
  obtain ⟨_,⟨g,hg,rfl⟩,havoid⟩ := hor.exists_notMem_finite hf
  refine ⟨g,hg,Set.eq_of_subset_of_subset ?_ ?_⟩
  · rintro x ⟨⟨_,⟨s,hs,rfl⟩,he⟩,⟨y,hy,ey⟩⟩
    exfalso
    exact havoid (Set.mem_iUnion₂.mpr
      ⟨s,hs,_,⟨y,hy,ey.trans he.symm⟩,inv_smul_smul s _⟩)
  · rintro _ ⟨_,h,_⟩
    exact h.elim

/-- Explicit instance of the criterion for the partition into pairs. -/
theorem geometry : ∃ M : MPGeometry group (ℕ × Bool), ∀ A : Set (ℕ × Bool),
    A.Finite → M.cl A = acl group A := by
  refine ⟨{ cl := saturation
            mono := ?_
            ext := saturation_ext
            idem := ?_
            finite_character := ?_
            exchange := ?_
            invariant := ?_
            infinite := ?_
            modular := fun h k => saturation_modular h k
            higher := higher },fun _ h => (acl_eq h).symm⟩
  · rintro A B h _ ⟨y,hy,e⟩
    exact ⟨y,h hy,e⟩
  · intro A
    refine Set.eq_of_subset_of_subset ?_ (saturation_ext _)
    rintro _ ⟨_,⟨y,hy,e⟩,e'⟩
    exact ⟨y,hy,e.trans e'⟩
  · rintro A x ⟨y,hy,e⟩
    exact ⟨{y}, Set.finite_singleton _, Set.singleton_subset_iff.mpr hy,
      y, Set.mem_singleton _, e⟩
  · rintro A x y ⟨z,hz,e⟩ h
    rcases Set.mem_insert_iff.mp hz with rfl|h'
    · exact ⟨x, Set.mem_insert _ _,e.symm⟩
    · exact (h ⟨z,h',e⟩).elim
  · intro g A
    apply Set.eq_of_subset_of_subset
    · rintro _ ⟨x,⟨y,hy,e⟩,rfl⟩
      exact ⟨g • y,⟨y,hy,rfl⟩,(g.property y x).mpr e⟩
    · rintro x ⟨_,⟨y,hy,rfl⟩,e⟩
      refine ⟨g⁻¹ • x,⟨y,hy,(g.property y _).mp ?_⟩,smul_inv_smul _ _⟩
      change (g • y).1 = (g • (g⁻¹ • x)).1
      rw [smul_inv_smul]
      exact e
  · intro A hA
    obtain ⟨n,hn⟩ := (hA.image Prod.fst).exists_notMem
    exact ⟨(n,false),fun ⟨y,hy,e⟩ => hn ⟨y,hy,e⟩⟩

end Blocks
end MixedIdentities.Examples
