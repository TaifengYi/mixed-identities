module

public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Data.List.Sort

/-!
# Finite ordered sampling

This is the finite piece of the indiscernibles argument. Instead of thinning an
infinite sequence by Ramsey's theorem, draw one label per vertex, in order,
from a fixed ultrafilter. Projection to any increasing sublist of length n
has the same n-fold distribution. Thus any two such projections agree in
colour almost everywhere for every finite colouring. No independence of
the two sublists, or disjointness between them, is needed.
-/

open Filter List
namespace BST

noncomputable section
variable {V X : Type*} [DecidableEq V]

/-- Assign labels from left to right. The default off the list is irrelevant. -/
public def draw (u : Ultrafilter X) (d : X) : List V → Ultrafilter (V → X)
  | [] => pure (fun _ => d)
  | v :: vs => u.bind fun x => (draw u d vs).map (fun f => Function.update f v x)

private def many (u : Ultrafilter X) : ℕ → (List X → Prop) → Prop
  | 0, P => P []
  | n+1, P => ∀ᶠ x in u, many u n (fun xs => P (x :: xs))

variable (u : Ultrafilter X) (d : X)

private lemma unchanged {a : V} {l : List V} (ha : a ∉ l) (x : X) (f : V → X) :
    l.map (Function.update f a x) = l.map f := by
  apply List.map_congr_left
  exact fun b hb => Function.update_of_ne (show b ≠ a from fun e => ha (e ▸ hb)) _ _

private lemma projection {l s : List V} (hs : s <+ l) (hl : l.Nodup)
    (P : List X → Prop) :
    (∀ᶠ f in draw u d l, P (s.map f)) ↔ many u s.length P := by
  induction hs generalizing P with
  | slnil => rfl
  | @cons s l a h ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp hl
    have has : a ∉ s := fun hm => ha (h.subset hm)
    rw [draw]
    change (∀ᶠ x in u, ∀ᶠ f in draw u d l, P (s.map (Function.update f a x))) ↔ _
    simp only [unchanged has, ih ht, eventually_const]
  | @cons_cons s l a h ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp hl
    have has : a ∉ s := fun hm => ha (h.subset hm)
    rw [draw, List.length_cons, many]
    change (∀ᶠ x in u, ∀ᶠ f in draw u d l, P ((a :: s).map (Function.update f a x))) ↔ _
    simp only [List.map_cons, Function.update_self, unchanged has]
    exact Filter.eventually_congr (Eventually.of_forall fun x => ih ht (fun xs => P (x :: xs)))

/-- Two projections have equal colour on a large set of assignments. -/
public theorem same_colour {l s t : List V} (hl : l.Nodup)
    (hs : s <+ l) (ht : t <+ l) (heq : s.length = t.length)
    {B : Type*} [Finite B] (colour : List X → B) :
    ∀ᶠ f in draw u d l, colour (s.map f) = colour (t.map f) := by
  have h : ∀ᶠ f in draw u d l, ∃ b, colour (s.map f) = b :=
    Eventually.of_forall fun _ => ⟨_, rfl⟩
  obtain ⟨b, hb⟩ := Ultrafilter.eventually_exists_iff.mp h
  have ht' : ∀ᶠ f in draw u d l, colour (t.map f) = b := by
    apply (projection u d ht hl (fun xs => colour xs = b)).mpr
    rw [← heq]
    exact (projection u d hs hl (fun xs => colour xs = b)).mp hb
  exact (hb.and ht').mono fun _ hh => hh.1.trans hh.2.symm

/-- A directed constraint on two labels can be imposed along with the colours. -/
public theorem two_labels {l : List V} (hl : l.Nodup) {v w : V} (h : [v,w] <+ l)
    (R : X → X → Prop) (hr : ∀ᶠ x in u, ∀ᶠ y in u, R x y) :
    ∀ᶠ (f : V → X) in draw u d l, R (f v) (f w) := by
  let P : List X → Prop
    | [x,y] => R x y
    | _ => False
  have hp : many u [v,w].length P := by
    simp only [List.length_cons, List.length_nil, many]
    exact hr
  exact (projection u d h hl P).mpr hp

end
end BST
