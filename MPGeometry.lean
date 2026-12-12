module

public import MPSimple
public import Mathlib.Data.Fintype.Prod

/-!
# Marimon–Pinsker geometries and simplification

The higher Neumann hypothesis is stated with independence, also for loops.
For modularity we use the equivalent base monotonicity formulation of
Marimon–Pinsker, Fact 2.21. Only one instance of that property is needed:
a point independent from a line stays independent after either point of
that line is added to the base.

We work with the underlying action, without a faithfulness hypothesis.
-/

namespace BST

/-- Independence over a base, as in [MP, Definition 2.14]. -/
@[expose] public def MPIndependent {X : Type*} (cl : Set X → Set X)
    (A B C : Set X) : Prop :=
  cl (A ∪ C) ∩ cl (B ∪ C) = cl C

/-- The higher Neumann condition of [MP, Definition 2.23], with an orbit over
the base expressed using an element fixing that base pointwise. -/
@[expose] public def HigherNeumann (G : Type*) {X : Type*} [Group G] [MulAction G X]
    (cl : Set X → Set X) : Prop :=
  ∀ {B : Set X} {a : X}, B.Finite → cl {a} ∩ cl B = cl ∅ →
  ∀ {C : Set X}, C.Finite → ∀ {S : Set G}, S.Finite →
  ∃ h : G, (∀ b ∈ B, h • b = b) ∧
    cl ((fun i => i • (h • a)) '' S) ∩ cl C = cl ∅

/-- An invariant infinite-dimensional higher Neumann modular pregeometry.
Infinite dimension means that no finite set spans, and modularity is expressed
by base monotonicity of independence [MP, Fact 2.21]. -/
public structure MPGeometry (G X : Type*) [Group G] [MulAction G X] where
  cl : Set X → Set X
  mono : Monotone cl
  ext : ∀ A : Set X, A ⊆ cl A
  idem : ∀ A : Set X, cl (cl A) = cl A
  finite_character : ∀ {A : Set X} {x : X}, x ∈ cl A →
    ∃ B : Set X, B.Finite ∧ B ⊆ A ∧ x ∈ cl B
  exchange : ∀ {A : Set X} {x y : X}, x ∈ cl (insert y A) → x ∉ cl A → y ∈ cl (insert x A)
  invariant : ∀ (g : G) (A : Set X), (g • ·) '' cl A = cl ((g • ·) '' A)
  infinite : ∀ {A : Set X}, A.Finite → ∃ y, y ∉ cl A
  modular : ∀ {A B C D : Set X}, B ⊆ C → C ⊆ D →
    MPIndependent cl A D B → MPIndependent cl A D C
  higher : HigherNeumann G cl

namespace MPGeometry

variable {G X : Type*} [Group G] [MulAction G X] (M : MPGeometry G X)

public theorem span_le {A B : Set X} (h : A ⊆ M.cl B) : M.cl A ⊆ M.cl B :=
  (M.mono h).trans (M.idem B).subset

public theorem point_le {x : X} {B : Set X} (h : x ∈ M.cl B) : M.cl {x} ⊆ M.cl B :=
  M.span_le (Set.singleton_subset_iff.mpr h)

public theorem point_independent {x : X} {B : Set X} (h : x ∉ M.cl B) :
    M.cl {x} ∩ M.cl B = M.cl ∅ := by
  refine Set.eq_of_subset_of_subset ?_
    (Set.subset_inter (M.mono (Set.empty_subset _)) (M.mono (Set.empty_subset _)))
  intro y hy
  by_contra h0
  have hxy : x ∈ M.cl {y} := by
    simpa using M.exchange (A := ∅) (y := x) (by simpa using hy.1) h0
  exact h (M.point_le hy.2 hxy)

/-- Independent points are precisely loops and points outside the given span. -/
public theorem independent_iff {x : X} {B : Set X} :
    M.cl {x} ∩ M.cl B = M.cl ∅ ↔ x ∈ M.cl ∅ ∨ x ∉ M.cl B := by
  constructor
  · intro h
    by_cases hb : x ∈ M.cl B
    · exact Or.inl (h.subset ⟨M.ext _ (Set.mem_singleton x),hb⟩)
    · exact Or.inr hb
  · rintro (h | h)
    · exact Set.eq_of_subset_of_subset
        (fun _ hy => M.point_le h hy.1)
        (Set.subset_inter (M.mono (Set.empty_subset _)) (M.mono (Set.empty_subset _)))
    · exact M.point_independent h

/-- For a non-loop, every finite span can be escaped while fixing the base. -/
public theorem escape {B : Set X} {a : X} (hB : B.Finite) (ha : a ∉ M.cl B)
    {C : Set X} (hC : C.Finite) :
    ∃ h : G, (∀ b ∈ B, h • b = b) ∧ h • a ∉ M.cl C := by
  obtain ⟨h,hfix,hind⟩ := M.higher hB (M.point_independent ha) hC (Set.finite_singleton 1)
  refine ⟨h,hfix,fun hc => ?_⟩
  have hm : h • a ∈ M.cl ∅ :=
    hind.subset ⟨M.ext _ ⟨1, Set.mem_singleton _, one_smul _ _⟩,hc⟩
  have hi := M.invariant h ∅
  rw [Set.image_empty] at hi
  obtain ⟨z,hz,he⟩ := hi.symm.subset hm
  exact ha (M.mono (Set.empty_subset _) ((MulAction.injective h he) ▸ hz))

public theorem finite_orbit_mem {B : Set X} {a : X} (hB : B.Finite)
    (hf : {y : X | ∃ g : G, (∀ b ∈ B, g • b = b) ∧ g • a = y}.Finite) :
    a ∈ M.cl B := by
  by_contra h
  obtain ⟨g,hg,ho⟩ := M.escape hB h hf
  exact ho (M.ext _ ⟨g,hg,rfl⟩)

/-- Base monotonicity gives the consequence of the dimension computation:
the points of the moving set remain independent of the base over one of them. -/
public theorem separate {A B : Set X} {x y : X}
    (hi : M.cl A ∩ M.cl B = M.cl ∅) (hx : x ∈ A) (hy : y ∈ A)
    (hne : x ∉ M.cl {y}) : x ∉ M.cl (insert y B) := by
  have hi' : MPIndependent M.cl B A ∅ := by
    simpa only [MPIndependent, Set.union_empty, Set.inter_comm (M.cl B)] using
      (show M.cl B ∩ M.cl A = M.cl ∅ by rw [Set.inter_comm, hi])
  have hi'' := M.modular (Set.empty_subset _) (Set.singleton_subset_iff.mpr hy) hi'
  unfold MPIndependent at hi''
  rw [Set.union_singleton, Set.union_singleton, Set.insert_eq_of_mem hy] at hi''
  exact fun h => hne (hi''.subset ⟨h,M.ext A hx⟩)

private theorem point_eq {x y : X} (hx : x ∉ M.cl ∅) (h : x ∈ M.cl {y}) :
    M.cl {x} = M.cl {y} :=
  Set.eq_of_subset_of_subset (M.point_le h) (M.point_le (by
    simpa using M.exchange (A := ∅) (y := y) (by simpa using h) hx))

private theorem spans_left {a b x y : X} (hx : x ∈ M.cl {a,b}) (hy : y ∈ M.cl {a,b})
    (hny : y ∉ M.cl ∅) (hne : x ∉ M.cl {y}) : a ∈ M.cl {x,y} := by
  by_contra h
  have hxb : x ∈ M.cl {b} := by
    by_contra hn
    have hab := M.exchange (A := {b}) hx hn
    by_cases hyx : y ∈ M.cl {x}
    · exact hne ((M.point_eq hny hyx).symm.subset (M.ext _ (Set.mem_singleton _)))
    have hyxb : y ∈ M.cl {b,x} := by
      apply M.span_le (A := {a,b}) _ hy
      rw [Set.pair_comm b x]
      exact Set.insert_subset hab
        (Set.singleton_subset_iff.mpr (M.ext _ (by simp)))
    have hbyx := M.exchange (A := {x}) hyxb hyx
    rw [Set.pair_comm y x] at hbyx
    exact h (M.span_le (A := {x,b}) (Set.insert_subset
      (M.ext _ (Set.mem_insert _ _)) (Set.singleton_subset_iff.mpr hbyx)) hab)
  have hyb : y ∉ M.cl {b} := fun h' => hne ((M.point_eq hny h').symm.subset hxb)
  have hax := M.exchange (A := {b}) hy hyb
  have hnx : x ∉ M.cl ∅ := fun h' => hne (M.mono (Set.empty_subset _) h')
  have hbx : b ∈ M.cl {x} := by
    simpa using M.exchange (A := ∅) (y := b) (by simpa using hxb) hnx
  have hby : b ∈ M.cl {x,y} := M.mono (Set.singleton_subset_iff.mpr
    (Set.mem_insert _ _)) hbx
  exact h (M.span_le (A := {y,b}) (Set.insert_subset
    (M.ext _ (by simp)) (Set.singleton_subset_iff.mpr hby)) hax)

private theorem line_eq {a b x y : X} (hx : x ∈ M.cl {a,b}) (hy : y ∈ M.cl {a,b})
    (hny : y ∉ M.cl ∅) (hne : x ∉ M.cl {y}) : M.cl {x,y} = M.cl {a,b} := by
  refine Set.eq_of_subset_of_subset
    (M.span_le (Set.insert_subset hx (Set.singleton_subset_iff.mpr hy))) (M.span_le ?_)
  refine Set.insert_subset (M.spans_left hx hy hny hne) (Set.singleton_subset_iff.mpr ?_)
  rw [Set.pair_comm] at hx hy
  exact M.spans_left hx hy hny hne

/-- Points of the simplification are the closed sets of rank one. -/
public structure Point where
  carrier : Set X
  is_point : ∃ x, x ∉ M.cl ∅ ∧ carrier = M.cl {x}

namespace Point

variable {M}

private theorem eq_of_carrier {p q : M.Point} (h : p.carrier = q.carrier) : p = q := by
  cases p; cases q
  simp only [Point.mk.injEq] at *
  exact h

private noncomputable def rep (p : M.Point) : X := p.is_point.choose

private theorem rep_nonloop (p : M.Point) : p.rep ∉ M.cl ∅ := p.is_point.choose_spec.1

private theorem rep_spec (p : M.Point) : p.carrier = M.cl {p.rep} := p.is_point.choose_spec.2

private theorem rep_mem (p : M.Point) : p.rep ∈ p.carrier :=
  p.rep_spec.symm.subset (M.ext _ (Set.mem_singleton _))

public def translate (g : G) (p : M.Point) : M.Point where
  carrier := (g • ·) '' p.carrier
  is_point := by
    refine ⟨g • p.rep, ?_, ?_⟩
    · intro h
      have eq := M.invariant g ∅
      rw [Set.image_empty] at eq
      obtain ⟨x,hx,he⟩ := eq.symm.subset h
      exact p.rep_nonloop ((MulAction.injective g he) ▸ hx)
    · rw [p.rep_spec, M.invariant, Set.image_singleton]

public instance : MulAction G M.Point where
  smul := translate
  one_smul p := by
    apply eq_of_carrier
    change ((1 : G) • ·) '' p.carrier = _
    simp
  mul_smul g h p := by
    apply eq_of_carrier
    change ((g * h) • ·) '' p.carrier = (g • ·) '' ((h • ·) '' p.carrier)
    simp only [Set.image_image, mul_smul]

private theorem smul_carrier (g : G) (p : M.Point) :
    (g • p).carrier = (g • ·) '' p.carrier := rfl

private theorem axis (g : G) (p : M.Point) :
    (g • p).carrier = M.cl {g • p.rep} := by
  rw [smul_carrier, p.rep_spec, M.invariant, Set.image_singleton]

private theorem fix_of_rep {g : G} {p : M.Point} (h : g • p.rep = p.rep) : g • p = p :=
  eq_of_carrier (by rw [axis, h, p.rep_spec])

private theorem rep_equiv {p : M.Point} {x : X} (h : p.carrier = M.cl {x}) {A : Set X} :
    p.rep ∈ M.cl A ↔ x ∈ M.cl A := by
  constructor
  · intro hp
    have hx : x ∈ p.carrier := h.symm.subset (M.ext _ (Set.mem_singleton _))
    exact M.point_le hp (p.rep_spec.subset hx)
  · intro hx
    exact M.point_le hx (h.subset p.rep_mem)

private theorem rep_eq {p q : M.Point} (h : p.rep ∈ M.cl {q.rep}) : p = q :=
  eq_of_carrier (p.rep_spec.trans ((M.point_eq p.rep_nonloop h).trans q.rep_spec.symm))

end Point

private noncomputable def flat (A : Set M.Point) : Set M.Point :=
  Point.rep ⁻¹' M.cl (Point.rep '' A)

private theorem flat_mono : Monotone M.flat :=
  fun _ _ h _ hx => M.mono (Set.image_mono h) hx

private theorem flat_ext (A : Set M.Point) : A ⊆ M.flat A :=
  fun p hp => M.ext _ ⟨p,hp,rfl⟩

private theorem flat_idem (A : Set M.Point) : M.flat (M.flat A) = M.flat A := by
  refine Set.eq_of_subset_of_subset ?_ (M.flat_ext _)
  have h : Point.rep '' M.flat A ⊆ M.cl (Point.rep '' A) := by
    rintro _ ⟨p,hp,rfl⟩
    exact hp
  exact fun _ hx => M.span_le h hx

private theorem flat_single (p : M.Point) : M.flat {p} = {p} := by
  refine Set.eq_of_subset_of_subset ?_ (M.flat_ext _)
  intro q h
  change q.rep ∈ M.cl (Point.rep '' {p}) at h
  rw [Set.image_singleton] at h
  exact Set.mem_singleton_iff.mpr (Point.rep_eq h)

private theorem flat_empty : M.flat ∅ = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun p h => ?_
  change p.rep ∈ M.cl (Point.rep '' ∅) at h
  rw [Set.image_empty] at h
  exact p.rep_nonloop h

private theorem flat_exchange {A : Set M.Point} {p q : M.Point}
    (h : p ∈ M.flat (insert q A)) (hp : p ∉ M.flat A) : q ∈ M.flat (insert p A) := by
  change p.rep ∈ M.cl (Point.rep '' insert q A) at h
  change q.rep ∈ M.cl (Point.rep '' insert p A)
  rw [Set.image_insert_eq] at h ⊢
  exact M.exchange h hp

private theorem flat_line {a b p q : M.Point} (hp : p ∈ M.flat {a,b})
    (hq : q ∈ M.flat {a,b}) (hne : p ≠ q) :
    M.flat {p,q} = M.flat {a,b} := by
  have hn : p.rep ∉ M.cl {q.rep} := fun h => hne (Point.rep_eq h)
  change p.rep ∈ M.cl (Point.rep '' {a,b}) at hp
  change q.rep ∈ M.cl (Point.rep '' {a,b}) at hq
  simp only [flat, Set.image_insert_eq, Set.image_singleton] at hp hq ⊢
  rw [M.line_eq hp hq q.rep_nonloop hn]

private theorem flat_infinite {A : Set M.Point} (ha : A.Finite) :
    ∃ p, p ∉ M.flat A := by
  obtain ⟨x,hx⟩ := M.infinite (ha.image Point.rep)
  have hn : x ∉ M.cl ∅ := fun h => hx (M.mono (Set.empty_subset _) h)
  let p : M.Point := ⟨M.cl {x}, x, hn, rfl⟩
  exact ⟨p,fun h => hx ((Point.rep_equiv (p := p) (x := x) rfl).mp h)⟩

private theorem flat_equivariant (g : G) {A : Set M.Point} {p : M.Point}
    (hp : p ∈ M.flat A) : g • p ∈ M.flat ((g • ·) '' A) := by
  apply (Point.rep_equiv (Point.axis g p)).mpr
  have h : g • p.rep ∈ M.cl ((g • ·) '' (Point.rep '' A)) :=
    (M.invariant g _).subset ⟨p.rep,hp,rfl⟩
  apply M.span_le _ h
  rintro _ ⟨_, ⟨q,hq,rfl⟩, rfl⟩
  exact (Point.rep_equiv (Point.axis g q)).mp
    (M.ext _ ⟨g • q, ⟨q,hq,rfl⟩,rfl⟩)

private theorem flat_escape {B : Set M.Point} {a : M.Point} (hb : B.Finite)
    (ha : a ∉ M.flat B) {C : Set M.Point} (hc : C.Finite) :
    ∃ h : G, (∀ b ∈ B, h • b = b) ∧ h • a ∉ M.flat C := by
  obtain ⟨h,hfix,ho⟩ := M.escape (a := a.rep) (hb.image Point.rep) ha (hc.image Point.rep)
  exact ⟨h, fun b h' => Point.fix_of_rep (hfix _ ⟨b,h',rfl⟩),
    fun h' => ho ((Point.rep_equiv (Point.axis h a)).mp h')⟩

private theorem flat_move {B : Set M.Point} {a : M.Point} (hb : B.Finite)
    (ha : a ∉ M.flat B) {S : Set G} (hs : S.Finite) :
    ∃ h : G, (∀ b ∈ B, h • b = b) ∧
      ∀ i ∈ S, ∀ j ∈ S, i • (h • a) ≠ j • (h • a) →
        i • (h • a) ∉ M.flat (insert (j • (h • a)) B) := by
  have hb' := hb.image Point.rep
  have hind := M.point_independent (x := a.rep) (B := Point.rep '' B) ha
  obtain ⟨h,hfix,ho⟩ := M.higher hb' hind hb' hs
  refine ⟨h, fun b h' => Point.fix_of_rep (hfix _ ⟨b,h',rfl⟩), ?_⟩
  intro i hi j hj hne hin
  have haxis (k : G) : (k • (h • a)).carrier = M.cl {k • (h • a.rep)} := by
    rw [← mul_smul, Point.axis, mul_smul]
  have hn : i • (h • a.rep) ∉ M.cl {j • (h • a.rep)} := by
    intro hy
    apply hne
    apply Point.rep_eq
    apply (Point.rep_equiv (haxis i)).mpr
    rw [← Point.rep_spec, haxis]
    exact hy
  apply M.separate ho ⟨i,hi,rfl⟩ ⟨j,hj,rfl⟩ hn
  change (i • (h • a)).rep ∈ M.cl (Point.rep '' insert (j • (h • a)) B) at hin
  rw [Set.image_insert_eq] at hin
  have h := (Point.rep_equiv (haxis i)).mp hin
  apply M.span_le _ h
  refine Set.insert_subset ?_ ((Set.subset_insert _ _).trans (M.ext _))
  apply (Point.rep_equiv (haxis j)).mpr
  exact M.ext _ (Set.mem_insert _ _)

/-- Delete loops and identify parallel points. The action on the resulting
type is induced from the original one and need not be faithful. -/
public noncomputable def simplify : SimpleMP G M.Point where
  cl := M.flat
  mono := M.flat_mono
  ext := M.flat_ext
  idem := M.flat_idem
  single := M.flat_single
  exchange := M.flat_exchange
  empty := M.flat_empty
  infinite := M.flat_infinite
  equivariant := M.flat_equivariant
  line := M.flat_line
  move := M.flat_move
  escape := M.flat_escape

/-- With no algebraicity, use the identity closure. Its higher Neumann
property amounts to avoiding finitely many inverse images. -/
public def of_no_algebraicity (G X : Type*) [Group G] [MulAction G X] [Infinite X]
    (ha : ∀ {B : Set X} {a : X}, B.Finite → a ∉ B →
      {y : X | ∃ g : G, (∀ b ∈ B, g • b = b) ∧ g • a = y}.Infinite) :
    MPGeometry G X where
  cl A := A
  mono := monotone_id
  ext := fun _ => Set.Subset.rfl
  idem := fun _ => rfl
  finite_character := fun {_} {x} hx =>
    ⟨{x}, Set.finite_singleton _, Set.singleton_subset_iff.mpr hx, Set.mem_singleton _⟩
  exchange := by
    intro A x y h hn
    rcases Set.mem_insert_iff.mp h with he | hm
    · exact Set.mem_insert_iff.mpr (.inl he.symm)
    · exact (hn hm).elim
  invariant := fun _ _ => rfl
  infinite := by
    intro A h
    obtain ⟨x,_,hx⟩ := Set.infinite_univ.exists_notMem_finite h
    exact ⟨x,hx⟩
  modular := by
    intro A B C D hbc hcd hind
    unfold MPIndependent at *
    apply Set.eq_of_subset_of_subset
    · rintro x ⟨hx,hy⟩
      rcases hx with hx | hc
      · have hd : x ∈ D := hy.elim id (fun hc => hcd hc)
        exact hbc (hind.subset ⟨Or.inl hx,Or.inl hd⟩)
      · exact hc
    · exact fun _ hx => ⟨Or.inr hx, Or.inr hx⟩
  higher := by
    intro B a hB hi C hC S hS
    have ho : a ∉ B := fun h => hi.subset ⟨Set.mem_singleton _,h⟩
    let := hC.to_subtype
    let := hS.to_subtype
    let : Fintype ↥C := Fintype.ofFinite _
    let : Fintype ↥S := Fintype.ofFinite _
    let f := fun p : (↥S × ↥C) => p.1.val⁻¹ • p.2.val
    obtain ⟨x,⟨g,hg,rfl⟩,hx⟩ := (ha hB ho).exists_notMem_finite (Set.finite_range f)
    refine ⟨g,hg,Set.eq_empty_iff_forall_notMem.mpr ?_⟩
    rintro _ ⟨⟨i,hi,rfl⟩,h⟩
    exact hx ⟨(⟨i,hi⟩,⟨_,h⟩), inv_smul_smul i _⟩

end MPGeometry
end BST
