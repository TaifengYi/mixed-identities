module

public import Sampling
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Finset.Sort
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.Algebra.Group.Action.Pi

/-!
# Ordered lists and transport of blocks

A partial translation on a finite set of vertices is used only on the
sublist where its target is still present. The source and target appear
in the same order, so their concatenated blocks have equal orbit colour.
We include an arbitrary fixed tuple to enforce pointwise stabilizers.
-/

namespace BST
open Filter List

variable {V X : Type*}

/-- Enumerate a finite set in strictly increasing label order. -/
public theorem enumerate (s : Finset V) (q : V → ℚ) (hi : Set.InjOn q (↑s)) :
    ∃ l : List V, (∀ v, v ∈ l ↔ v ∈ s) ∧ l.Pairwise (fun x y => q x < q y) := by
  let cmp := fun a b => decide (q a ≤ q b)
  let l := s.toList.mergeSort cmp
  have hp : l.Perm s.toList := List.mergeSort_perm _ _
  have hm : ∀ v, v ∈ l ↔ v ∈ s := fun v => hp.mem_iff.trans Finset.mem_toList
  have hn : l.Pairwise (· ≠ ·) := hp.nodup_iff.mpr s.nodup_toList
  have hs : l.Pairwise (fun x y => q x ≤ q y) := by
    have tr : ∀ a b c, cmp a b = true → cmp b c = true → cmp a c = true := by
      simp only [cmp, decide_eq_true_eq]
      exact fun _ _ _ => le_trans
    have tot : ∀ a b, (cmp a b || cmp b a) = true := by
      simp only [cmp, Bool.or_eq_true, decide_eq_true_eq]
      exact fun _ _ => le_total _ _
    simpa only [cmp, decide_eq_true_eq] using List.pairwise_mergeSort tr tot s.toList
  refine ⟨l, hm, (hs.and hn).imp_of_mem ?_⟩
  intro a b ha hb h
  exact lt_of_le_of_ne h.1 (fun he => h.2 (hi ((hm a).mp ha) ((hm b).mp hb) he))

public theorem no_repeat {q : V → ℚ} {l : List V}
    (hl : l.Pairwise (fun x y => q x < q y)) : l.Nodup :=
  hl.imp fun h e => (ne_of_lt h) (congrArg q e)

public theorem sub_of_order {q : V → ℚ} {s l : List V}
    (hs : s.Pairwise (fun x y => q x < q y))
    (hl : l.Pairwise (fun x y => q x < q y)) (h : s ⊆ l) : s <+ l := by
  let : Std.Antisymm (fun x y => q x < q y) :=
    ⟨fun _ _ h₁ h₂ => False.elim (lt_asymm h₁ h₂)⟩
  exact List.sublist_of_subperm_of_pairwise ((no_repeat hs).subperm h) hs hl

/-- Restrict a translation to all the edges internal to the given vertex set. -/
public theorem matching_sublists (l : List V) (q : V → ℚ)
    (hl : l.Pairwise (fun x y => q x < q y)) (t : V → V)
    (ht : ∀ x y, x ∈ l → y ∈ l → t x ∈ l → t y ∈ l → q x < q y → q (t x) < q (t y)) :
    ∃ s : List V, s <+ l ∧ s.map t <+ l ∧ ∀ x, x ∈ l → t x ∈ l → x ∈ s := by
  classical
  let s := l.filter (fun x => decide (t x ∈ l))
  have hm : ∀ x, x ∈ s ↔ x ∈ l ∧ t x ∈ l := by simp [s]
  have hsl : s <+ l := List.filter_sublist
  refine ⟨s, hsl, ?_, fun x a b => (hm x).mpr ⟨a,b⟩⟩
  apply sub_of_order _ hl
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact ((hm y).mp hy).2
  · rw [List.pairwise_map]
    refine (hl.sublist hsl).imp_of_mem ?_
    intro x y hx hy
    obtain ⟨a,b⟩ := (hm x).mp hx
    obtain ⟨c,d⟩ := (hm y).mp hy
    exact ht x y a c b d

section
variable {G Ω : Type*} [Group G] [MulAction G Ω]
  (hG : ∀ n : ℕ, Finite (Quotient (MulAction.orbitRel G (Fin n → Ω))))
  [DecidableEq V] (u : Ultrafilter X) (d : X)

include hG in
private theorem tuple_event {J : Type*} [Finite J] (B : List X → J → Ω)
    {l s t : List V} (hl : l.Nodup) (hs : s <+ l) (ht : t <+ l)
    (he : s.length = t.length) :
    ∀ᶠ (p : V → X) in draw u d l, ∃ g : G, ∀ j, g • B (s.map p) j = B (t.map p) j := by
  let _ := Fintype.ofFinite J
  let e := Fintype.equivFin J
  let R := MulAction.orbitRel G (Fin (Fintype.card J) → Ω)
  let _ : Finite (Quotient R) := hG _
  let colour : List X → Quotient R := fun xs => Quotient.mk R (B xs ∘ e.symm)
  apply (same_colour u d hl hs ht he colour).mono
  intro p h
  have hr := Quotient.exact h.symm
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hr)
  refine ⟨g, fun j => ?_⟩
  simpa only [Pi.smul_apply, Function.comp_apply, Equiv.symm_apply_apply]
    using congrFun hg (e j)

include hG in
/-- One group element works on all the requested edges and fixes the anchor tuple. -/
public theorem transport {J : Type*} [Finite J] (B : X → J → Ω) (P : Finset Ω)
    {l s : List V} (hl : l.Nodup) (hs : s <+ l) (t : V → V) (ht : s.map t <+ l) :
    ∀ᶠ (p : V → X) in draw u d l, ∃ g : G, (∀ a ∈ P, g • a = a) ∧
      ∀ v ∈ s, ∀ j, g • B (p v) j = B (p (t v)) j := by
  let _ := Fintype.ofFinite J
  let obs : List X → (↥P ⊕ (Fin s.length × J)) → Ω :=
    fun xs => Sum.elim (fun a => a.val) (fun ij => B (xs.getD ij.1.val d) ij.2)
  apply (tuple_event hG u d obs hl hs ht (by simp)).mono
  rintro p ⟨g, hg⟩
  refine ⟨g, fun a ha => hg (.inl ⟨a,ha⟩), ?_⟩
  intro v hv j
  obtain ⟨i, hi, hv'⟩ := List.mem_iff_getElem.mp hv
  have hi' : s[i]? = some v := List.getElem?_eq_some_iff.mpr ⟨hi, hv'⟩
  simpa only [obs, Sum.elim_inr, List.getD_eq_getElem?_getD, List.getElem?_map,
    hi', Option.map_some, Option.getD_some] using hg (.inr (⟨i, hi⟩, j))

end
end BST
