module

public import Mathlib.Algebra.Group.Action.Pi
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Fintype.Option
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Pi
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Set.Finite.Powerset
public import Mathlib.Data.Set.Finite.Lattice

/-!
# Permutation actions from the introduction

An edge is a two-element subset of the naturals. The partition model is
`ℕ × Bool`, with the pairs given by the fibres of the first projection.
-/

@[expose] public section
namespace MixedIdentities.Examples

open Equiv

variable {G X : Type*} [Group G] [MulAction G X]

/-- The orbit of a point under the pointwise stabilizer of a set. -/
def fixedOrbit (G : Type*) {X : Type*} [Group G] [MulAction G X]
    (A : Set X) (x : X) : Set X :=
  {y | ∃ g : G, (∀ z ∈ A, g • z = z) ∧ g • x = y}

/-- Algebraic closure on finite parameter sets. -/
def acl (G : Type*) {X : Type*} [Group G] [MulAction G X] (A : Set X) : Set X :=
  {x | (fixedOrbit G A x).Finite}

private theorem fix_mem_acl (G : Type*) {X : Type*} [Group G] [MulAction G X]
    {A : Set X} {x : X} (hx : x ∈ A) : x ∈ acl G A := by
  refine (Set.finite_singleton x).subset ?_
  rintro y ⟨g,hg,rfl⟩
  exact hg _ hx

/-- A finite set of patterns suffices even if there is no preferred way to
assign a pattern to an orbit. Take the pattern of a representative. -/
private theorem byPattern (G : Type*) {X : Type*} [Group G] [MulAction G X]
    {I C : Type*} [Finite C] (c : (I → X) → C)
    (h : ∀ x y, c x = c y → ∃ g : G, ∀ i, g • x i = y i) :
    Finite (Quotient (MulAction.orbitRel G (I → X))) := by
  apply Finite.of_injective (fun q => c q.out)
  intro p q e
  obtain ⟨g,hg⟩ := h q.out p.out e.symm
  have he : @Quotient.mk _ (MulAction.orbitRel G (I → X)) p.out = ⟦q.out⟧ :=
    Quotient.sound (MulAction.orbitRel_apply.mpr
      (MulAction.mem_orbit_iff.mpr ⟨g,funext hg⟩))
  simpa only [Quotient.out_eq] using he

/-- Extend an equality-pattern match to a permutation, one swap at a time. -/
private theorem matchEq {I : Type*} [Finite I] (a b : I → ℕ)
    (h : ∀ i j, a i = a j ↔ b i = b j) : ∃ p : Perm ℕ, ∀ i, p (a i) = b i := by
  classical
  let _ := Fintype.ofFinite I
  suffices ∀ s : Finset I, ∃ p : Perm ℕ, ∀ i ∈ s, p (a i) = b i by
    obtain ⟨p,hp⟩ := this Finset.univ
    exact ⟨p,fun i => hp i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by simp⟩
  | @insert j t _ ih =>
    obtain ⟨p,hp⟩ := ih
    refine ⟨swap (p (a j)) (b j) * p, ?_⟩
    intro i hi
    rw [Perm.mul_apply]
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact swap_apply_left _ _
    by_cases e : a i = a j
    · rw [e,swap_apply_left,(h i j).mp e]
    rw [swap_apply_of_ne_of_ne (p.injective.ne e) (by rw [hp i hi]; exact mt (h i j).mpr e)]
    exact hp i hi

/-- The natural action of the full symmetric group on ℕ. -/
theorem sym_oligomorphic (n : ℕ) :
    Finite (Quotient (MulAction.orbitRel (Perm ℕ) (Fin n → ℕ))) := by
  refine byPattern _ (fun x i j => x i = x j) ?_
  intro a b e
  exact matchEq a b (fun i j => Iff.of_eq (congrFun (congrFun e i) j))

theorem sym_acl {A : Set ℕ} (hA : A.Finite) : acl (Perm ℕ) A = A := by
  apply Set.Subset.antisymm _ (fun _ hx => fix_mem_acl _ hx)
  intro x h
  by_contra hx
  obtain ⟨y,hy⟩ := (hA.union (show (fixedOrbit (Perm ℕ) A x).Finite from h)).exists_notMem
  exact hy (.inr ⟨swap x y, fun z hz => swap_apply_of_ne_of_ne
    (by rintro rfl; contradiction) (by rintro rfl; exact hy (.inl hz)), swap_apply_left x y⟩)

/-- An unordered pair of distinct naturals. -/
def Edge := {s : Set ℕ // ∃ a b : ℕ, a ≠ b ∧ s = {a,b}}

namespace Edge

def edge (a b : ℕ) (h : a ≠ b) : Edge := ⟨{a,b},a,b,h,rfl⟩

theorem comm (a b : ℕ) (h : a ≠ b) : edge a b h = edge b a h.symm :=
  Subtype.ext (Set.pair_comm _ _)

def move (p : Perm ℕ) (e : Edge) : Edge := ⟨p '' e.val,by
  obtain ⟨a,b,h,he⟩ := e.property
  exact ⟨p a,p b,p.injective.ne h,by rw [he, Set.image_pair]⟩⟩

instance : MulAction (Perm ℕ) Edge where
  smul := move
  one_smul e := by
    apply Subtype.ext
    change (1 : Perm ℕ) '' e.val = e.val
    exact Set.image_id _
  mul_smul p q e := by
    apply Subtype.ext
    change (p * q) '' e.val = p '' (q '' e.val)
    rw [Set.image_image]
    rfl

@[simp] theorem smul_edge (p : Perm ℕ) (a b : ℕ) (h : a ≠ b) :
    p • edge a b h = edge (p a) (p b) (p.injective.ne h) :=
  Subtype.ext (Set.image_pair p a b)

theorem oligomorphic (n : ℕ) :
    Finite (Quotient (MulAction.orbitRel (Perm ℕ) (Fin n → Edge))) := by
  classical
  choose a b hab he using (fun x : Edge => x.property)
  let f (x : Fin n → Edge) (i : Fin n × Bool) := if i.2 then a (x i.1) else b (x i.1)
  refine byPattern _ (fun x i j => f x i = f x j) ?_
  intro x y h
  obtain ⟨p,hp⟩ := matchEq (f x) (f y) (fun i j => Iff.of_eq (congrFun (congrFun h i) j))
  refine ⟨p,fun i => ?_⟩
  apply Subtype.ext
  change p '' (x i).val = (y i).val
  rw [he,he,Set.image_pair]
  rw [show p (a (x i)) = a (y i) from hp (i,true),
      show p (b (x i)) = b (y i) from hp (i,false)]

def endpoints (A : Set Edge) : Set ℕ := ⋃ e ∈ A, e.val

theorem endpoint_algebraic {A : Set Edge} (hA : A.Finite)
    {e : Edge} (he : e.val ⊆ endpoints A) : e ∈ acl (Perm ℕ) A := by
  have h : (endpoints A).Finite := hA.biUnion (fun d _ => by
    obtain ⟨a,b,_,h⟩ := d.property
    rw [h]
    exact (Set.finite_singleton b).insert a)
  have efin : {d : Edge | d.val ⊆ endpoints A}.Finite :=
    h.powerset.preimage (f := Subtype.val) Subtype.val_injective.injOn
  refine efin.subset ?_
  rintro _ ⟨p,hp,rfl⟩
  change p '' e.val ⊆ endpoints A
  rintro _ ⟨i,hi,rfl⟩
  obtain ⟨d,hd,hi'⟩ := Set.mem_iUnion₂.mp (he hi)
  refine Set.mem_iUnion₂.mpr ⟨d,hd,?_⟩
  have hm : p i ∈ (p • d).val := Set.mem_image_of_mem p hi'
  rwa [hp d hd] at hm


private theorem endpoint_mem {A : Set Edge} {e : Edge} (he : e ∈ A)
    {i : ℕ} (hi : i ∈ e.val) : i ∈ endpoints A := Set.mem_iUnion₂.mpr ⟨e,he,hi⟩

private theorem joins {a b : Edge} {i j : ℕ} (h : i ≠ j)
    (hi : i ∈ a.val) (hj : j ∈ b.val) : edge i j h ∈ acl (Perm ℕ) {a,b} :=
  endpoint_algebraic ((Set.finite_singleton b).insert a)
    (Set.pair_subset_iff.mpr
      ⟨endpoint_mem (e := a) (by simp) hi, endpoint_mem (e := b) (by simp) hj⟩)

/-- Even a closure operator not assumed to be modular spans the edge set
with two edges, provided it is invariant, satisfies exchange and contains
the finite stabilizer orbits. -/
theorem two_edges_span (cl : Set Edge → Set Edge)
    (ext : ∀ s, s ⊆ cl s) (mono : Monotone cl) (idem : ∀ s, cl (cl s) = cl s)
    (inv : ∀ (p : Perm ℕ) (s : Set Edge) (d : Edge), d ∈ cl s →
      p • d ∈ cl ((fun x => p • x) '' s))
    (ex : ∀ (s : Set Edge) (d e : Edge), d ∈ cl (insert e s) →
      d ∉ cl s → e ∈ cl (insert d s))
    (alg : ∀ s : Set Edge, s.Finite → acl (Perm ℕ) s ⊆ cl s) :
    cl {edge 1 2 (by decide), edge 1 3 (by decide)} = Set.univ := by
  let a := edge 1 2 (by decide)
  let b := edge 1 3 (by decide)
  let A := cl {a,b}
  have ha : a ∈ A := ext _ (by simp)
  have hb : b ∈ A := ext _ (by simp)
  have allpoints (j : ℕ) : j ∈ endpoints A := by
    by_cases j1 : j = 1
    · exact endpoint_mem ha (by simp [a, edge, j1])
    by_cases j2 : j = 2
    · exact endpoint_mem ha (by simp [a, edge, j2])
    by_cases j3 : j = 3
    · exact endpoint_mem hb (by simp [b, edge, j3])
    by_cases c : b ∈ cl {a}
    · let p := swap 3 j
      have h1 : p 1 = 1 := swap_apply_of_ne_of_ne (by decide) (Ne.symm j1)
      have h2 : p 2 = 2 := swap_apply_of_ne_of_ne (by decide) (Ne.symm j2)
      have h3 : p 3 = j := swap_apply_left _ _
      have fix : p • a = a := by simp [a,h1,h2]
      have hm := inv p {a} b c
      rw [Set.image_singleton, fix] at hm
      have hp : p • b ∈ A := mono (Set.singleton_subset_iff.mpr (by simp)) hm
      exact endpoint_mem hp (by unfold b; rw [smul_edge]; simp [edge,h3])
    · let d := edge 3 j (Ne.symm j3)
      have e : b ∈ cl (insert d {a}) := by
        rw [Set.pair_comm]
        exact alg _ ((Set.finite_singleton d).insert a)
          (joins (by decide : (1 : ℕ) ≠ 3) (by simp [a,edge]) (by simp [d,edge]))
      have m : d ∈ A := by
        rw [show A = cl {b,a} by simp [A,Set.pair_comm a b]]
        exact ex {a} b d e c
      exact endpoint_mem m (by simp [d,edge])
  refine Set.eq_univ_of_forall ?_
  rintro ⟨_,i,j,hij,rfl⟩
  obtain ⟨d,hd,hi⟩ := Set.mem_iUnion₂.mp (allpoints i)
  obtain ⟨e,he,hj⟩ := Set.mem_iUnion₂.mp (allpoints j)
  have hde : {d,e} ⊆ A := Set.pair_subset_iff.mpr ⟨hd,he⟩
  have hh := mono hde (alg _ ((Set.finite_singleton e).insert d) (joins hij hi hj))
  exact idem {a,b} ▸ (show edge i j hij ∈ cl (cl {a,b}) from hh)
end Edge

namespace Blocks

/-- Every permutation preserving the equivalence relation "same pair". -/
def group : Subgroup (Perm (ℕ × Bool)) where
  carrier := {g | ∀ x y, (g x).1 = (g y).1 ↔ x.1 = y.1}
  one_mem' _ _ := Iff.rfl
  mul_mem' {p q} hp hq x y := (hp (q x) (q y)).trans (hq x y)
  inv_mem' {p} hp x y := by
    simpa only [Perm.inv_def, Equiv.apply_symm_apply] using (hp (p.symm x) (p.symm y)).symm

def rename (p : Perm ℕ) : group :=
  ⟨p.prodCongr (Equiv.refl Bool),fun _ _ => p.injective.eq_iff⟩

def flips (f : ℕ → Bool) : group :=
  ⟨⟨fun x => (x.1, if f x.1 then !x.2 else x.2),
    fun x => (x.1, if f x.1 then !x.2 else x.2),
    by rintro ⟨k,b⟩; cases hf : f k <;> simp [hf],
    by rintro ⟨k,b⟩; cases hf : f k <;> simp [hf]⟩,fun _ _ => Iff.rfl⟩

/-- Orbits on tuples are exactly the equality and pair-incidence patterns. -/
theorem same_orbit {I : Type*} [Finite I] (a b : I → ℕ × Bool) :
    (∃ g : group, ∀ i, g • a i = b i) ↔
      (∀ i j, (a i).1 = (a j).1 ↔ (b i).1 = (b j).1) ∧
      (∀ i j, a i = a j ↔ b i = b j) := by
  classical
  constructor
  · rintro ⟨g,hg⟩
    constructor
    · intro i j
      rw [← hg i, ← hg j]
      exact (g.property _ _).symm
    · intro i j
      rw [← hg i, ← hg j]
      exact g.val.injective.eq_iff.symm
  rintro ⟨h₁,h₂⟩
  obtain ⟨p,hp⟩ := matchEq (fun i => (a i).1) (fun i => (b i).1) h₁
  let f (k : ℕ) := decide (∃ i, (a i).1 = k ∧ (a i).2 ≠ (b i).2)
  refine ⟨rename p * flips f,fun i => ?_⟩
  change (p (a i).1, if f (a i).1 then !(a i).2 else (a i).2) = b i
  apply Prod.ext (hp i)
  change (if f (a i).1 then !(a i).2 else (a i).2) = (b i).2
  split
  · rename_i h
    obtain ⟨j,hj,hn⟩ := of_decide_eq_true h
    suffices (a i).2 ≠ (b i).2 from Bool.eq_not_of_ne this.symm |>.symm
    intro bad
    by_cases eq : a j = a i
    · exact hn ((congrArg Prod.snd eq).trans (bad.trans (congrArg Prod.snd ((h₂ j i).mp eq)).symm))
    have an : (a j).2 ≠ (a i).2 := fun e => eq (Prod.ext hj e)
    have bn : (b j).2 ≠ (b i).2 := fun e => eq ((h₂ j i).mpr (Prod.ext ((h₁ j i).mp hj) e))
    exact hn (by rw [Bool.eq_not_of_ne an, Bool.eq_not_of_ne bn, bad])
  · rename_i h
    by_contra bad
    exact h (decide_eq_true ⟨i,rfl,bad⟩)

theorem oligomorphic (n : ℕ) :
    Finite (Quotient (MulAction.orbitRel group (Fin n → ℕ × Bool))) := by
  refine byPattern _ (fun x => ((fun i j => (x i).1 = (x j).1), (fun i j => x i = x j))) ?_
  intro x y h
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  exact (same_orbit x y).mpr ⟨fun i j => Iff.of_eq (congrFun (congrFun h₁ i) j),
    fun i j => Iff.of_eq (congrFun (congrFun h₂ i) j)⟩

/-- The algebraic closure of a finite set is precisely the union of the
blocks meeting the set. -/
theorem acl_eq {A : Set (ℕ × Bool)} (hA : A.Finite) :
    acl group A = {x | ∃ y ∈ A, y.1 = x.1} := by
  ext x
  constructor
  · intro hx
    by_contra missed
    have ho : (fixedOrbit group A x).Finite := hx
    obtain ⟨k,hk⟩ := ((hA.image Prod.fst).union (ho.image Prod.fst)).exists_notMem
    have hm : rename (swap x.1 k) • x ∈ fixedOrbit group A x := by
      refine ⟨_,?_,rfl⟩
      intro y hy
      exact Prod.ext (swap_apply_of_ne_of_ne (fun e => missed ⟨y,hy,e⟩)
        (fun e => hk (.inl ⟨y,hy,e⟩))) rfl
    exact hk (.inr ⟨_,hm,swap_apply_left _ _⟩)
  · rintro ⟨y,hy,he⟩
    refine (Set.finite_range (fun b : Bool => (x.1,b))).subset ?_
    rintro _ ⟨g,hg,rfl⟩
    refine ⟨(g • x).2,Prod.ext ?_ rfl⟩
    have eq : (g • y).1 = (g • x).1 := (g.property y x).mpr he
    rwa [hg y hy,he] at eq

end Blocks

namespace Rationals

/-- The order-preserving permutation group of the rationals. -/
def group : Subgroup (Perm ℚ) where
  carrier := {p | StrictMono p}
  one_mem' := strictMono_id
  mul_mem' {p q} hp hq := (show StrictMono p from hp).comp (show StrictMono q from hq)
  inv_mem' {p} hp := by
    change StrictMono p at hp
    intro x y h
    apply hp.lt_iff_lt.mp
    simpa only [Perm.inv_def,Equiv.apply_symm_apply] using h

private def stretch (b t x : ℚ) : ℚ := if x ≤ b then x else b + (x-b) * t

private theorem stretch_mono (b t : ℚ) (ht : 0 < t) : StrictMono (stretch b t) := by
  intro x y h
  unfold stretch
  split <;> rename_i hx <;> split <;> rename_i hy
  · exact h
  · exact lt_of_le_of_lt hx (lt_add_of_pos_right _ (mul_pos (sub_pos.mpr (lt_of_not_ge hy)) ht))
  · exact (hx (h.le.trans hy)).elim
  · exact add_lt_add_right (mul_lt_mul_of_pos_right (sub_lt_sub_right h b) ht) _

private theorem stretch_inv (b t x : ℚ) (ht : 0 < t) :
    stretch b t⁻¹ (stretch b t x) = x := by
  by_cases h : x ≤ b
  · simp [stretch,h]
  have hh := lt_add_of_pos_right b (mul_pos (sub_pos.mpr (lt_of_not_ge h)) ht)
  simp only [stretch, ite_eq_right h, ite_eq_right hh.not_ge, add_sub_cancel_left,
    mul_inv_cancel_right₀ ht.ne',add_sub_cancel]

/-- A positive rescaling above a cut leaves the order below the cut unchanged. -/
private theorem move_right {b x y : ℚ} (hx : b < x) (hy : b < y) :
    ∃ p : group, (∀ z ≤ b, p.val z = z) ∧ p.val x = y := by
  let t := (y-b)/(x-b)
  have ht : 0 < t := div_pos (sub_pos.mpr hy) (sub_pos.mpr hx)
  let p : Perm ℚ := ⟨stretch b t, stretch b t⁻¹,
    fun z => stretch_inv b t z ht,fun z => by
      simpa only [inv_inv] using stretch_inv b t⁻¹ z (inv_pos.mpr ht)⟩
  refine ⟨⟨p,stretch_mono b t ht⟩,fun z hz => ?_,?_⟩
  · exact ite_eq_left hz
  · change stretch b t x = y
    rw [stretch,ite_eq_right hx.not_ge]
    exact (congrArg (b + ·) (mul_div_cancel₀ (y-b) (sub_pos.mpr hx).ne')).trans
      (add_sub_cancel b y)

private theorem cutoff {I : Type*} {x y : ℚ} (s : Finset I) (a : I → ℚ)
    (hx : ∀ i ∈ s, a i < x) (hy : ∀ i ∈ s, a i < y) :
    ∃ b, b < x ∧ b < y ∧ ∀ i ∈ s, a i ≤ b := by
  rcases s.eq_empty_or_nonempty with h|h
  · obtain ⟨b,hb⟩ := exists_lt (min x y)
    exact ⟨b,lt_of_lt_of_le hb (min_le_left _ _),lt_of_lt_of_le hb (min_le_right _ _),
      by simp [h]⟩
  obtain ⟨i,hi,hm⟩ := s.exists_max_image a h
  exact ⟨a i, hx i hi,hy i hi,hm⟩

/-- Two rational tuples have the same orbit precisely when all strict
comparisons agree. Equalities therefore agree as well. -/
theorem same_orbit {I : Type*} [Finite I] (a b : I → ℚ) :
    (∃ g : group, ∀ i, g • a i = b i) ↔ ∀ i j, a i < a j ↔ b i < b j := by
  classical
  constructor
  · rintro ⟨g,hg⟩ i j
    rw [← hg i, ← hg j]
    exact (show StrictMono g.val from g.property).lt_iff_lt.symm
  intro cmp
  let _ := Fintype.ofFinite I
  suffices ∀ s : Finset I, ∃ g : group, ∀ i ∈ s, g.val (a i) = b i by
    obtain ⟨g,hg⟩ := this Finset.univ
    exact ⟨g,fun i => hg i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h|h
    · exact ⟨1,by simp [h]⟩
    obtain ⟨i,hi,hmax⟩ := s.exists_max_image a h
    let t := s.filter (fun j => a j < a i)
    have sub : t ⊂ s := (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
      ⟨i,hi, by simp⟩
    obtain ⟨g,hg⟩ := ih t sub
    have ord : StrictMono g.val := g.property
    have ht (j : I) (hj : j ∈ t) : a j < a i := (Finset.mem_filter.mp hj).2
    obtain ⟨c,hc,hc',hc''⟩ := cutoff (x := g.val (a i)) (y := b i) t b
      (fun j hj => (hg j hj) ▸ ord (ht j hj))
      (fun j hj => (cmp j i).mp (ht j hj))
    obtain ⟨k,hk,hk'⟩ := move_right hc hc'
    refine ⟨k*g,fun j hj => ?_⟩
    change k.val (g.val (a j)) = b j
    rcases (hmax j hj).lt_or_eq with lt|eq
    · have hmem : j ∈ t := Finset.mem_filter.mpr ⟨hj,lt⟩
      rw [hg j hmem]
      exact hk _ (hc'' j hmem)
    · have he : b j = b i := le_antisymm
        (le_of_not_gt (fun l => (ne_of_lt ((cmp i j).mpr l)) eq.symm))
        (le_of_not_gt (fun l => (ne_of_lt ((cmp j i).mpr l)) eq))
      rw [eq,he,hk']

theorem oligomorphic (n : ℕ) :
    Finite (Quotient (MulAction.orbitRel group (Fin n → ℚ))) := by
  refine byPattern _ (fun x i j => x i < x j) ?_
  exact fun x y h => (same_orbit x y).mpr
    (fun i j => Iff.of_eq (congrFun (congrFun h i) j))

private theorem above (s : Set ℚ) (h : s.Finite) (x : ℚ) :
    ∃ y : ℚ, x < y ∧ ∀ z ∈ s, x < z → y < z := by
  let t := h.toFinset.filter (fun z => x < z)
  have mem (z : ℚ) : z ∈ t ↔ z ∈ s ∧ x < z := by simp [t]
  rcases t.eq_empty_or_nonempty with ht|ht
  · obtain ⟨y,hy⟩ := exists_gt x
    refine ⟨y,hy, fun z hz hlt => ?_⟩
    have hmem := (mem z).mpr ⟨hz,hlt⟩
    simp [ht] at hmem
  have hu := ((mem _).mp (t.min'_mem ht)).2
  obtain ⟨y,hy,hy'⟩ := exists_between hu
  exact ⟨y,hy,fun z hz hlt => lt_of_lt_of_le hy'
    (t.min'_le z ((mem z).mpr ⟨hz,hlt⟩))⟩

/-- No new element has finite orbit over finitely many rational parameters. -/
theorem acl_eq {A : Set ℚ} (hA : A.Finite) : acl group A = A := by
  apply Set.Subset.antisymm _ (fun _ hx => fix_mem_acl _ hx)
  intro x h
  by_contra hx
  have ho : (fixedOrbit group A x).Finite := h
  obtain ⟨y,hy,hs⟩ := above _ (hA.union ho) x
  let _ : Finite A := hA.to_subtype
  let t (u : ℚ) : Option A → ℚ := fun i => i.elim u Subtype.val
  have cmp : ∀ i j, t x i < t x j ↔ t y i < t y j := by
    rintro (_|i) (_|j)
    · exact iff_of_false (lt_irrefl x) (lt_irrefl y)
    · exact ⟨hs j.val (.inl j.property),fun l => hy.trans l⟩
    · have ne : x ≠ i.val := by rintro rfl; exact hx i.property
      refine ⟨fun l => lt_trans l hy,fun l => ?_⟩
      exact lt_of_not_ge (fun e => l.not_ge (hs i.val (.inl i.property) (lt_of_le_of_ne e ne)).le)
    · exact Iff.rfl
  obtain ⟨g,hg⟩ := (same_orbit (t x) (t y)).mpr cmp
  have hm : y ∈ fixedOrbit group A x := ⟨g,fun z hz => hg (some ⟨z,hz⟩),hg none⟩
  exact (lt_irrefl y) (hs _ (.inr hm) hy)

end Rationals
end MixedIdentities.Examples
