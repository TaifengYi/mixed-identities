module

public import WalkOrder
public import Trajectory
public import Transport

/-!
# Realizing a regular word

Both applications use the same finite ordered walk. A local transport
hypothesis for equal-length ordered sublists and a two-point condition
on the endpoint suffice. The input ultrafilter only organizes the finitely
many choices, including one coherent choice for each variable.
-/

namespace BST
open Monoid.Coprod Filter List

variable {ι : Type*}

private lemma orient (s : Finset (FreeGroup ι)) (w : FreeGroup ι)
    (ha : 1 ∈ s) (hb : w ∈ s) (hw : w ≠ 1) :
    ∃ q : FreeGroup ι → ℚ, Set.InjOn q (↑s) ∧ q 1 < q w ∧
      ∀ i x y, x ∈ s → y ∈ s → FreeGroup.of i * x ∈ s → FreeGroup.of i * y ∈ s →
        q x < q y → q (FreeGroup.of i * x) < q (FreeGroup.of i * y) := by
  obtain ⟨f, hf, hi⟩ := walk_order s
  rcases lt_or_gt_of_ne (show f 1 ≠ f w from fun he => hw (hf ha hb he).symm) with h | h
  · exact ⟨f, hf, h, hi⟩
  · refine ⟨fun x => -(f x), fun _ hx _ hy eq => hf hx hy (neg_injective eq),
      neg_lt_neg h, ?_⟩
    intro i x y hx hy ha' hb' h'
    exact neg_lt_neg (hi i y x hy hx hb' ha' (neg_lt_neg_iff.mp h'))

private lemma ordered (s : Finset (FreeGroup ι)) (w : FreeGroup ι) (hw : w ≠ 1) :
    ∃ l : List (FreeGroup ι), l.Nodup ∧ [1,w] <+ l ∧
      ∀ i : ι, ∃ a : List (FreeGroup ι), a <+ l ∧ a.map (FreeGroup.of i * ·) <+ l ∧
        ∀ x ∈ s, FreeGroup.of i * x ∈ s → x ∈ a := by
  classical
  let t := insert 1 (insert w s)
  have h1 : 1 ∈ t := by simp [t]
  have hw' : w ∈ t := by simp [t]
  have sub : s ⊆ t := fun _ hx => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
  obtain ⟨q, hi, hq, hinc⟩ := orient t w h1 hw' hw
  obtain ⟨l, hm, hl⟩ := enumerate t q hi
  refine ⟨l, no_repeat hl, sub_of_order (List.pairwise_pair.mpr hq) hl ?_, ?_⟩
  · intro x hx
    rcases List.mem_pair.mp hx with rfl | rfl
    · exact (hm _).mpr h1
    · exact (hm _).mpr hw'
  · intro i
    obtain ⟨a, hs, ht, ha⟩ := matching_sublists l q hl (FreeGroup.of i * ·)
      (fun x y hx hy hx' hy' => hinc i x y ((hm _).mp hx) ((hm _).mp hy)
        ((hm _).mp hx') ((hm _).mp hy'))
    exact ⟨a, hs, ht, fun x hx hx' => ha x ((hm _).mpr (sub hx)) ((hm _).mpr (sub hx'))⟩

variable {G Ω I X : Type*} [Group G] [MulAction G Ω] [Finite ι] [DecidableEq ι]

/-- Realization from a supply of finite block transports. -/
public theorem realize (D : Control G Ω I) (w : G ∗ FreeGroup ι) (hw : snd w ≠ 1)
    (k : I) (u : Ultrafilter X) (d : X) (pt : X → Ω) (allowed : G → Prop)
    (block : ∀ (j : I) (C : Finset G) (l a : List (FreeGroup ι)) (t : FreeGroup ι → FreeGroup ι),
      l.Nodup → a <+ l → a.map t <+ l →
      ∀ᶠ (p : FreeGroup ι → X) in draw u d l, ∃ h : G, allowed h ∧
        ∀ v ∈ a, ∀ c ∈ C, D.rel j (c • pt (p (t v))) (h • c • pt (p v)))
    (R : X → X → Prop) (hR : ∀ᶠ x in u, ∀ᶠ y in u, R x y) :
    ∃ (g : ι → G) (x y : X), (∀ i, allowed (g i)) ∧ R x y ∧
      D.rel k (fst w • pt y) (lift (MonoidHom.id G) (FreeGroup.lift g) w • pt x) := by
  obtain ⟨s,C,j,hword⟩ := trajectory D w 1 1 k
  obtain ⟨l,hn,hpair,hsub⟩ := ordered s (snd w) hw
  have hall : ∀ᶠ (p : FreeGroup ι → X) in draw u d l,
      ∀ i : ι, ∃ h : G, allowed h ∧
        ∀ v ∈ s, FreeGroup.of i * v ∈ s → ∀ c ∈ C,
          D.rel j (c • pt (p (FreeGroup.of i * v))) (h • c • pt (p v)) := by
    apply eventually_all.mpr
    intro i
    obtain ⟨a, ha, hb, hc⟩ := hsub i
    apply (block j C l a (FreeGroup.of i * ·) hn ha hb).mono
    rintro p ⟨g,hg,h⟩
    exact ⟨g,hg,fun v hv hv' => h v (hc v hv hv')⟩
  obtain ⟨p,hp,hend⟩ := (hall.and (two_labels u d hn hpair R hR)).exists
  choose g hg he using hp
  refine ⟨g, p 1, p (snd w), hg, hend, ?_⟩
  simpa only [mul_one, one_smul, Function.comp_apply] using hword (pt ∘ p) g he

end BST
