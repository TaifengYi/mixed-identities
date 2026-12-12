module

public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.Field.Basic

/-!
# An increasing order on a finite free-group walk

A word of maximal reduced length has at most one neighbour in the set.
Insert this leaf into the rational order of the old vertices. The unique
incident edge prescribes a cut, and the remaining edges impose no new
constraints.
-/

namespace BST

/-- Put a new point in a strictly separated cut, avoiding the old labels. -/
private theorem fresh_cut (l r old : Finset ℚ)
    (sep : ∀ x ∈ l, ∀ y ∈ r, x < y) :
    ∃ q : ℚ, q ∉ old ∧ (∀ x ∈ l, x < q) ∧ (∀ y ∈ r, q < y) := by
  have upper : ∃ b : ℚ, (∀ x ∈ l, x < b) ∧ (∀ y ∈ r, b ≤ y) := by
    rcases r.eq_empty_or_nonempty with hr | hr
    · subst r
      rcases l.eq_empty_or_nonempty with hl | hl
      · subst l
        exact ⟨0, by simp⟩
      · obtain ⟨b, hb⟩ := exists_gt (l.max' hl)
        exact ⟨b, fun x hx => lt_of_le_of_lt (l.le_max' x hx) hb, by simp⟩
    · exact ⟨r.min' hr, fun x hx => sep x hx _ (r.min'_mem hr),
        fun y hy => r.min'_le y hy⟩
  obtain ⟨b, hb, hb'⟩ := upper
  let a := l ∪ old.filter (· < b)
  have ha : ∀ x ∈ a, x < b := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact hb x h
    · exact (Finset.mem_filter.mp h).2
  have pick : ∃ q : ℚ, q < b ∧ ∀ x ∈ a, x < q := by
    rcases a.eq_empty_or_nonempty with h | h
    · obtain ⟨q, hq⟩ := exists_lt b
      exact ⟨q, hq, by simp [h]⟩
    · obtain ⟨q, hl, hu⟩ := exists_between (ha _ (a.max'_mem h))
      exact ⟨q, hu, fun x hx => lt_of_le_of_lt (a.le_max' x hx) hl⟩
  obtain ⟨q, hq, hqa⟩ := pick
  refine ⟨q, ?_, fun x hx => hqa _ (Finset.mem_union.mpr (.inl hx)),
    fun y hy => lt_of_lt_of_le hq (hb' y hy)⟩
  intro ho
  exact (lt_irrefl q) (hqa q (Finset.mem_union.mpr
    (.inr (Finset.mem_filter.mpr ⟨ho, hq⟩))))

variable {ι : Type*}

private def letter (p : ι × Bool) : FreeGroup ι := FreeGroup.mk [p]

private theorem inv_letter (p : ι × Bool) : letter (p.1, !p.2) = (letter p)⁻¹ := rfl

private theorem letter_ne_one (p : ι × Bool) : letter p ≠ 1 := by
  rcases p with ⟨i, _|_⟩
  · exact inv_ne_one.mpr (FreeGroup.of_ne_one i)
  · exact FreeGroup.of_ne_one i

/-- A generator can take a longest vertex to a shorter one only by cancelling
its first letter. -/
private theorem shorter_head [DecidableEq ι] (p : ι × Bool) (z : FreeGroup ι)
    (h : (letter p * z).toWord.length ≤ z.toWord.length) :
    z.toWord.head? = some (p.1, !p.2) := by
  rcases p with ⟨i, b⟩
  by_contra hn
  change z.toWord.head? ≠ some (i, !b) at hn
  rw [letter, FreeGroup.toWord_mk_mul_eq, ite_eq_right hn, List.length_cons] at h
  exact Nat.not_succ_le_self _ h

/-- Every partially defined signed generator is increasing. -/
private def WalkInc (s : Finset (FreeGroup ι)) (f : FreeGroup ι → ℚ) : Prop :=
  ∀ (p : ι × Bool) (x y : FreeGroup ι), x ∈ s → y ∈ s →
    letter p * x ∈ s → letter p * y ∈ s →
    f x < f y → f (letter p * x) < f (letter p * y)

/-- Place the new vertex compared to all old vertices whose images under
the same signed generator are also old. -/
private theorem insert_cut (s : Finset (FreeGroup ι)) (z : FreeGroup ι)
    (unique : ∀ p q : ι × Bool, letter p * z ∈ s → letter q * z ∈ s → p = q)
    (f : FreeGroup ι → ℚ) (inc : WalkInc s f) :
    ∃ a : ℚ, a ∉ s.image f ∧
      ∀ (p : ι × Bool) (y : FreeGroup ι), letter p * z ∈ s → y ∈ s →
        letter p * y ∈ s →
        (f (letter p * y) < f (letter p * z) → f y < a) ∧
        (f (letter p * z) < f (letter p * y) → a < f y) := by
  classical
  let l := s.filter fun x => ∃ p : ι × Bool, letter p * z ∈ s ∧ letter p * x ∈ s ∧
    f (letter p * x) < f (letter p * z)
  let r := s.filter fun x => ∃ p : ι × Bool, letter p * z ∈ s ∧ letter p * x ∈ s ∧
    f (letter p * z) < f (letter p * x)
  have sep : ∀ a ∈ l.image f, ∀ b ∈ r.image f, a < b := by
    intro a ha b hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨hxs, p, hpz, hpx, hxz⟩ := Finset.mem_filter.mp hx
    obtain ⟨hys, q, hqz, hqy, hzy⟩ := Finset.mem_filter.mp hy
    obtain rfl := unique p q hpz hqz
    have h := inc (p.1, !p.2) _ _ hpx hqy
    simp only [inv_letter, inv_mul_cancel_left] at h
    exact h hxs hys (lt_trans hxz hzy)
  obtain ⟨a, ha, hl, hr⟩ := fresh_cut (l.image f) (r.image f) (s.image f) sep
  refine ⟨a, ha, ?_⟩
  intro p y hpz hy hpy
  constructor
  · intro h
    exact hl _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hy, p, hpz, hpy, h⟩))
  · intro h
    exact hr _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hy, p, hpz, hpy, h⟩))

private theorem build_order (s : Finset (FreeGroup ι)) :
    ∃ f : FreeGroup ι → ℚ, Set.InjOn f (↑s) ∧ WalkInc s f := by
  classical
  induction s using Finset.induction_on_max_value
      (fun x : FreeGroup ι => x.toWord.length) with
  | empty =>
    exact ⟨fun _ => 0, by simp, by simp [WalkInc]⟩
  | insert z s hz hmax ih =>
    obtain ⟨f, hinj, inc⟩ := ih
    have unique : ∀ p q : ι × Bool, letter p * z ∈ s → letter q * z ∈ s → p = q := by
      intro p q hp hq
      have he := (shorter_head p z (hmax _ hp)).symm.trans (shorter_head q z (hmax _ hq))
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj (Option.some.inj he)
      exact Prod.ext h₁ (Bool.not_inj h₂)
    obtain ⟨a, ha, cut⟩ := insert_cut s z unique f inc
    let g := Function.update f z a
    have gz : g z = a := Function.update_self _ _ _
    have old : ∀ x ∈ s, g x = f x := by
      intro x hx
      exact Function.update_of_ne (show x ≠ z from fun h => hz (h ▸ hx)) _ _
    have inj : Set.InjOn g (↑(insert z s : Finset (FreeGroup ι))) := by
      rw [Finset.coe_insert, Set.injOn_insert (show z ∉ (s : Set _) from hz)]
      constructor
      · intro x hx y hy he
        rw [old x hx, old y hy] at he
        exact hinj hx hy he
      · rintro ⟨x, hx, he⟩
        rw [gz, old x hx] at he
        exact ha (Finset.mem_image.mpr ⟨x, hx, he⟩)
    -- When both images are old, only a comparison with z needs attention.
    have forward : ∀ (p : ι × Bool) (x y : FreeGroup ι),
        x ∈ insert z s → y ∈ insert z s → letter p * x ∈ s → letter p * y ∈ s →
        g x < g y → g (letter p * x) < g (letter p * y) := by
      intro p x y hx hy hpx hpy h
      rw [old _ hpx, old _ hpy]
      rcases Finset.mem_insert.mp hx with hxz | hxs <;>
        rcases Finset.mem_insert.mp hy with hyz | hys
      · rw [hxz, hyz] at h
        exact False.elim (lt_irrefl _ h)
      · subst x
        rw [gz, old y hys] at h
        rcases lt_trichotomy (f (letter p * z)) (f (letter p * y)) with h₁ | h₁ | h₁
        · exact h₁
        · exact False.elim (hz ((mul_left_cancel (hinj hpx hpy h₁)).symm ▸ hys))
        · exact False.elim ((not_lt_of_gt h) ((cut p y hpx hys hpy).1 h₁))
      · subst y
        rw [old x hxs, gz] at h
        rcases lt_trichotomy (f (letter p * x)) (f (letter p * z)) with h₁ | h₁ | h₁
        · exact h₁
        · exact False.elim (hz (mul_left_cancel (hinj hpx hpy h₁) ▸ hxs))
        · exact False.elim ((not_lt_of_gt h) ((cut p x hpy hxs hpx).2 h₁))
      · rw [old x hxs, old y hys] at h
        exact inc p x y hxs hys hpx hpy h
    refine ⟨g, inj, ?_⟩
    intro p x y hx hy hpx hpy h
    -- The new vertex cannot occur both as a source and as a target
    -- for one signed generator. Reverse all edges when needed.
    by_cases hnew : letter p * z ∈ insert z s
    · have hpz : letter p * z ∈ s := by
        rcases Finset.mem_insert.mp hnew with he | he
        · exact False.elim (letter_ne_one p (mul_right_cancel (he.trans (one_mul z).symm)))
        · exact he
      have target_old (t : FreeGroup ι) (ht : t ∈ insert z s)
          (hpt : letter p * t ∈ insert z s) : letter p * t ∈ s := by
        rcases Finset.mem_insert.mp hpt with he | he
        · have ht' : t ∈ s := by
            rcases Finset.mem_insert.mp ht with htz | hts
            · subst t
              exact False.elim (hz (he ▸ hpz))
            · exact hts
          have hi : letter (p.1, !p.2) * z ∈ s := by
            rw [inv_letter, ← he, inv_mul_cancel_left]
            exact ht'
          have hf : (!p.2) = p.2 := congrArg Prod.snd (unique _ _ hi hpz)
          exact False.elim ((Bool.not_eq_self p.2).mp hf)
        · exact he
      exact forward p x y hx hy (target_old _ hx hpx) (target_old _ hy hpy) h
    · have source_old (t : FreeGroup ι) (ht : t ∈ insert z s)
          (hpt : letter p * t ∈ insert z s) : t ∈ s :=
        (Finset.mem_insert.mp ht).resolve_left (fun he => hnew (he ▸ hpt))
      rcases lt_trichotomy (g (letter p * x)) (g (letter p * y)) with h₁ | h₁ | h₁
      · exact h₁
      · have he : x = y := mul_left_cancel (inj hpx hpy h₁)
        exact False.elim (h.ne (congrArg g he))
      · have rev := forward (p.1, !p.2) _ _ hpy hpx
        simp only [inv_letter, inv_mul_cancel_left] at rev
        exact False.elim ((not_lt_of_gt h)
          (rev (source_old y hy hpy) (source_old x hx hpx) h₁))

/-- Any finite subset of a free group admits distinct rational labels making
every partial left translation by a generator strictly increasing. -/
public theorem walk_order {ι : Type*} (s : Finset (FreeGroup ι)) :
    ∃ f : FreeGroup ι → ℚ, Set.InjOn f (↑s) ∧
      ∀ (i : ι) (x y : FreeGroup ι), x ∈ s → y ∈ s →
        FreeGroup.of i * x ∈ s → FreeGroup.of i * y ∈ s →
        f x < f y → f (FreeGroup.of i * x) < f (FreeGroup.of i * y) := by
  obtain ⟨f, hf, inc⟩ := build_order s
  exact ⟨f, hf, fun i => inc (i, true)⟩

end BST
