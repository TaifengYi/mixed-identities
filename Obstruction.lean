module

public import TransvectionData
public import MPSimple
public import Mathlib.Data.Fintype.Pigeonhole
public import MPGeometry
public import Symplectic

/-!
# The obstruction to a higher Neumann action

The argument uses no continuity of the action on X. In the step excluding an
odd relation we prove a simultaneous avoidance lemma by exchange. This also
gives the finite coset avoidance needed in the manuscript without any counting.
-/

namespace BST
variable {G V X : Type*} [Group G] [MulAction G X]

namespace SimpleMP
variable (M : SimpleMP G X)

private theorem maps (g : G) {B C : Set X} (h : ∀ x ∈ B, g • x ∈ M.cl C)
    {x : X} (hx : x ∈ M.cl B) : g • x ∈ M.cl C := by
  have hs : (g • ·) '' B ⊆ M.cl C := by
    rintro _ ⟨a, ha, rfl⟩
    exact h a ha
  exact (M.idem C) ▸ (M.mono hs (M.equivariant g hx))

/-- A pointwise stabilizer can move a finite list away from a finite
target set, except for points already in the closure of its parameters. -/
public theorem avoid {S : Set X} (hS : S.Finite)
    {B T : Set X} (hB : B.Finite) (hT : T.Finite) :
    ∃ g : G, (∀ b ∈ B, g • b = b) ∧ ∀ x ∈ S, g • x ∈ T → g • x ∈ M.cl B := by
  classical
  induction S, hS using Set.Finite.induction_on generalizing B T with
  | empty => exact ⟨1, fun _ _ => one_smul _ _, by simp⟩
  | @insert a S _ hs ih =>
    by_cases ha : a ∈ M.cl B
    · obtain ⟨g, hg, hm⟩ := ih hB hT
      refine ⟨g, hg, ?_⟩
      rintro x (rfl|hx) ht
      · exact M.maps g (fun y hy => by rw [hg y hy]; exact M.ext _ hy) ha
      · exact hm x hx ht
    obtain ⟨k, hk, hka⟩ := M.escape hB ha (hB.union hT)
    obtain ⟨l, hl, hm⟩ := ih (hB.insert a) (hT.image (fun x => k⁻¹ • x))
    refine ⟨k*l, fun b hb => by rw [mul_smul, hl b (Set.mem_insert_of_mem _ hb), hk b hb], ?_⟩
    intro x hx
    rw [mul_smul]
    intro ht
    have inside : l • x ∈ M.cl (insert a B) := by
      rcases hx with rfl|hx
      · rw [hl _ (Set.mem_insert _ _)]
        exact M.ext _ (Set.mem_insert _ _)
      · exact hm _ hx ⟨_, ht, inv_smul_smul k _⟩
    have mem : k • (l • x) ∈ M.cl (insert (k • a) B) := by
      apply M.maps k _ inside
      rintro b (rfl|hb)
      · exact M.ext _ (Set.mem_insert _ _)
      · rw [hk b hb]
        exact M.ext _ (Set.mem_insert_of_mem _ hb)
    by_contra he
    apply hka
    exact M.mono (Set.insert_subset (Or.inr ht) Set.subset_union_left) (M.exchange mem he)

end SimpleMP

namespace TransvectionData
variable [AddCommGroup V] [Module (ZMod 2) V] [MulAction G V]
variable (D : TransvectionData G V) (M : SimpleMP G X)

local notation "F" => ZMod 2

private theorem dich (x : F) : x = 0 ∨ x = 1 :=
  (by decide : ∀ x : F, x = 0 ∨ x = 1) x

private theorem twice (x : V) : x + x = 0 := by
  have q : (1:F)+1=0 := by decide
  simpa only [add_smul, one_smul, zero_smul] using congrArg (fun a : F => a • x) q

private theorem symmB (u v : V) : D.β u v = D.β v u := by
  have he := D.alt (u+v)
  simp only [map_add, LinearMap.add_apply, D.alt, add_zero, zero_add] at he
  exact add_left_cancel (he.trans (twice (D.β v u)).symm)

private theorem commute_on (u v : V) (hu : D.β u v = 0) (x : X) :
    D.t u • (D.t v • x) = D.t v • (D.t u • x) := by
  have hc := D.conj (D.t v) u
  rw [D.act, hu, zero_smul, add_zero, mul_inv_eq_iff_eq_mul] at hc
  rw [← mul_smul, ← hc, mul_smul]

private theorem conj_on (g : G) (v : V) (x : X) :
    D.t (g • v) • (g • x) = g • (D.t v • x) := by
  rw [← D.conj, mul_smul, inv_smul_smul, mul_smul]

private theorem find_move (hinv : ∀ u, (D.t u)⁻¹ = D.t u) (x : X) (K : Subgroup G)
    (hK : (K : Set G).Finite) :
    ∃ v, D.t v • x ∉ M.cl ((fun k : G => k • x) '' (K : Set G)) := by
  let B := (fun k : G => k • x) '' (K : Set G)
  have hx : x ∈ B := ⟨1, K.one_mem, one_smul _ _⟩
  by_contra! hn
  have tv (u : V) : ∀ p ∈ M.cl B, D.t u • p ∈ M.cl B := by
    intro p hp
    apply M.maps _ _ hp
    rintro _ ⟨k, hk, rfl⟩
    have aux := D.conj_on k (k⁻¹ • u) x
    rw [smul_inv_smul] at aux
    rw [aux]
    apply M.maps k _ (hn _)
    rintro _ ⟨l, hl, rfl⟩
    exact M.ext B ⟨k*l, K.mul_mem hk hl, mul_smul _ _ _⟩
  let P := fun g : G => ∀ p ∈ M.cl B, g • p ∈ M.cl B
  have mul (g h : G) (a : P g) (b : P h) : P (g*h) := by
    intro p hp
    rw [mul_smul]
    exact a _ (b _ hp)
  have all (g : G) (hg : g ∈ Subgroup.closure (Set.range D.t)) : P g ∧ P g⁻¹ := by
    induction hg using Subgroup.closure_induction with
    | mem _ h => obtain ⟨u,rfl⟩ := h; rw [hinv]; exact ⟨tv u,tv u⟩
    | one => simp [P]
    | mul a b _ _ ha hb => rw [mul_inv_rev]; exact ⟨mul _ _ ha.1 hb.1, mul _ _ hb.2 ha.2⟩
    | inv a _ ha => rw [inv_inv]; exact ha.symm
  obtain ⟨g, _, hg⟩ := M.escape Set.finite_empty (a := x) (by simp [M.empty])
    (hK.image (fun k : G => k • x))
  exact hg ((all g (by rw [D.gen]; trivial)).1 _ (M.ext B hx))


include M in
/-- On every finite collection of directions moving x, a single pairing
functional has value one. This excludes an odd relation among these vectors. -/
public theorem finite_witness (hinv : ∀ u, (D.t u)⁻¹ = D.t u) (x : X)
    {s : Set V} (hs : s.Finite) (hm : ∀ u ∈ s, D.t u • x ≠ x) :
    ∃ w, ∀ u ∈ s, D.β u w = 1 := by
  let K := Subgroup.closure (D.t '' s)
  have hk : (K : Set G).Finite := D.fin hs
  let B := (fun k : G => k • x) '' (K : Set G)
  have hb : B.Finite := hk.image _
  have hx : x ∈ B := ⟨1, K.one_mem, one_smul _ _⟩
  have hu (u) (h : u ∈ s) : D.t u ∈ K := Subgroup.subset_closure ⟨u,h,rfl⟩
  obtain ⟨v,hv⟩ := D.find_move M hinv x K hk
  obtain ⟨h,hfix,hmove⟩ := M.move hb hv hk
  let z := h • (D.t v • x)
  let S := ((fun u => D.t u • z) '' s) \ {z}
  let T := (fun u => h • (D.t v • (D.t u • x))) '' s
  have outside (y) (hy : y ∈ S) : y ∉ M.cl (insert z B) := by
    obtain ⟨⟨u, h, rfl⟩,hne⟩ := hy
    have he := hmove _ (hu _ h) _ K.one_mem
    rw [one_smul] at he
    exact he hne
  obtain ⟨l,hl,ha⟩ := M.avoid (S:=S) ((hs.image _).sdiff) (hb.insert z)
    (show T.Finite from hs.image _)
  let g := l⁻¹ * h
  have gfix (b) (h : b ∈ B) : g • b = b := by
    unfold g; rw [mul_smul, hfix b h]
    exact inv_smul_eq_iff.mpr (hl b (Set.mem_insert_of_mem _ h)).symm
  have gz : g • (D.t v • x) = z := by
    change (l⁻¹ * h) • _ = _
    rw [mul_smul]
    exact inv_smul_eq_iff.mpr (hl z (Set.mem_insert _ _)).symm
  refine ⟨g • v, fun u hmem => (dich _).resolve_left ?_⟩
  intro hzero
  have eq : D.t u • z = g • (D.t v • (D.t u • x)) := by
    have a := D.conj_on g v x
    rw [gfix x hx, gz] at a
    have b := D.conj_on g v (D.t u • x)
    rw [gfix _ ⟨D.t u, hu u hmem, rfl⟩] at b
    rw [← a, D.commute_on u _ hzero, b]
  have ne : D.t u • z ≠ z := by
    rw [eq, ← gz]
    exact fun he => hm u hmem (MulAction.injective _ (MulAction.injective _ he))
  have hs' : D.t u • z ∈ S := ⟨⟨u,hmem,rfl⟩,ne⟩
  have ht : l • (D.t u • z) ∈ T := by
    refine ⟨u,hmem,?_⟩
    rw [eq, ← mul_smul, show l * g = h by simp [g]]
  have hy := ha _ hs' ht
  apply outside _ hs'
  rw [← inv_smul_smul l (D.t u • z)]
  apply M.maps l⁻¹ _ hy
  intro b h
  rw [inv_smul_eq_iff.mpr (hl b h).symm]
  exact M.ext _ h


private theorem both {A : Type*} [AddCommGroup A] (f g : A → F)
    (hf : ∀ a b, f (a+b) = f a + f b) (hg : ∀ a b, g (a+b) = g a + g b)
    (a b : A) (ha : f a = 1) (hb : g b = 1) : ∃ c, f c = 1 ∧ g c = 1 := by
  rcases dich (g a) with ga|ga
  · rcases dich (f b) with fb|fb
    · exact ⟨a+b, by rw [hf,ha,fb,add_zero], by rw [hg,ga,hb,zero_add]⟩
    · exact ⟨b,fb,hb⟩
  · exact ⟨a,ha,ga⟩

private theorem add_move {v u : V} {x : X} (hp : D.β u v = 1)
    (hf : D.t v • x = x) (hm : D.t u • x ≠ x) : D.t (u+v) • x ≠ x := by
  have e := D.conj_on (D.t v) u x
  rw [D.act, hp, one_smul, hf] at e
  rw [e]
  exact fun eq => hm (MulAction.injective (D.t v) (eq.trans hf.symm))

include M in
private theorem moving_partner (hinv : ∀ u, (D.t u)⁻¹ = D.t u) (x : X)
    {v : V} (hv : v ≠ 0) : ∃ w, D.t w • x ≠ x ∧ D.β v w = 1 := by
  obtain ⟨u,hu⟩ := D.find_move M hinv x ⊥ (by simp)
  have hux : D.t u • x ≠ x := fun h => hu (h.symm ▸
    M.ext _ (show x ∈ (fun g : G => g • x) '' (↑(⊥ : Subgroup G) : Set G)
      from ⟨1,Subgroup.one_mem _,one_smul _ _⟩))
  obtain ⟨p,hp⟩ := D.finite_witness M hinv x (Set.finite_singleton u) (by simpa)
  have hp' := hp u rfl
  rcases dich (D.β v u) with e|e
  · obtain ⟨b,hb⟩ := D.nd v hv
    obtain ⟨w, hw, h'⟩ := both (D.β u) (D.β v) (map_add _) (map_add _) p b hp' hb
    by_cases he : D.t w • x = x
    · exact ⟨u+w, D.add_move hw he hux, by rw [map_add,e,h',zero_add]⟩
    · exact ⟨w,he,h'⟩
  · exact ⟨u,hux,e⟩

/-- Indicator of the directions moving a point. -/
public noncomputable def χ (x : X) (u : V) : F := by
  classical
  exact if D.t u • x = x then 0 else 1

private theorem f1 {x : X} {u : V} : D.χ x u = 1 ↔ D.t u • x ≠ x := by
  classical
  simp [χ,show (0:F) ≠ 1 by decide]

include M in
private theorem certificate (hinv : ∀ u, (D.t u)⁻¹ = D.t u) (x : X) (u : V) :
    ∃ s : Set V, s.Finite ∧ (∀ v ∈ s, D.t v • x ≠ x) ∧
      ∀ w, (∀ v ∈ s, D.β v w = 1) → D.χ x u = D.β u w := by
  classical
  by_cases hm : D.t u • x = x
  · by_cases hu : u = 0
    · exact ⟨∅,Set.finite_empty,by simp,fun w _ => by subst u; simp [χ,hm]⟩
    obtain ⟨v,hv,hp⟩ := D.moving_partner M hinv x hu
    have hv' := D.add_move ((D.symmB v u).trans hp) hm hv
    refine ⟨{v, v+u},(Set.finite_singleton _).insert _,by simp [hv,hv'],?_⟩
    intro w hw
    have a := hw v (by simp)
    have b := hw (v+u) (by simp)
    rw [map_add, LinearMap.add_apply, a] at b
    have c := add_left_cancel (b.trans (add_zero _).symm)
    simp [χ,hm,c]
  · exact ⟨{u},Set.finite_singleton _,by simpa,fun w hw => (D.f1.mpr hm).trans (hw _ rfl).symm⟩

include M in
public theorem chi_add (hinv : ∀ u, (D.t u)⁻¹ = D.t u) (x : X) (u v : V) :
    D.χ x (u+v) = D.χ x u + D.χ x v := by
  obtain ⟨a, fa, ma, ea⟩ := D.certificate M hinv x u
  obtain ⟨b, fb, mb, eb⟩ := D.certificate M hinv x v
  obtain ⟨c, fc, mc, ec⟩ := D.certificate M hinv x (u+v)
  obtain ⟨w, hw⟩ := D.finite_witness M hinv x ((fa.union fb).union fc) (by
    rintro d ((ha|hb)|hc)
    · exact ma d ha
    · exact mb d hb
    · exact mc d hc)
  rw [ec w (fun i hi => hw i (Or.inr hi)), ea w (fun i hi => hw i (Or.inl (Or.inl hi))),
      eb w (fun i hi => hw i (Or.inl (Or.inr hi))), map_add, LinearMap.add_apply]

private theorem chi_equiv (x : X) (g : G) (u : V) :
    D.χ (g • x) (g • u) = D.χ x u := by
  classical
  simp only [χ, D.conj_on, (MulAction.injective g).eq_iff]

include M in
private theorem chi_tv (hinv : ∀ u, (D.t u)⁻¹ = D.t u) (x : X) (u v : V) :
    D.χ (D.t v • x) u = D.χ x u + D.β u v * D.χ x v := by
  have a := D.chi_equiv x (D.t v) ((D.t v)⁻¹ • u)
  rw [smul_inv_smul, hinv, D.act, D.chi_add M hinv] at a
  rcases dich (D.β u v) with e|e
  · have hzero : D.χ x 0 = 0 := by
      have h := D.chi_add M hinv x 0 0
      rw [zero_add] at h
      exact add_left_cancel (h.symm.trans (add_zero _).symm)
    simpa only [e,zero_smul,hzero,zero_mul] using a
  · simpa only [e,one_smul,one_mul] using a


include M in
private theorem tv_sep (hinv : ∀ u, (D.t u)⁻¹ = D.t u)
    {x : X} {u v : V} (hu : D.χ x u = 1) (he : D.t u • x = D.t v • x) :
    u = v := by
  have hv := D.f1.mpr (show D.t v • x ≠ x from he ▸ (D.f1.mp hu))
  have q (w : V) : D.β w u = D.β w v := by
    have a := congrArg (fun z => D.χ z w) he
    simp only [D.chi_tv M hinv, hu,hv,mul_one] at a
    exact add_left_cancel a
  by_contra h
  obtain ⟨w,hw⟩ := D.nd (u-v) (sub_ne_zero.mpr h)
  rw [D.symmB,map_sub,q w,sub_self] at hw
  exact (by decide : (0:F) ≠ 1) hw

include M in
private theorem tv_line (hinv : ∀ u, (D.t u)⁻¹ = D.t u)
    {x : X} {v : V} (hx : D.χ x v = 1) {a : X} (ha : D.χ a v = 1) :
    a ∈ M.cl {x,D.t v • x} := by
  have fixed (g : G) (hg : ∀ b ∈ ({x,D.t v • x} : Set X), g • b = b) : g • v = v := by
    have e := D.conj_on g v x
    rw [hg x (by simp), hg _ (by simp)] at e
    exact (D.tv_sep M hinv hx e.symm).symm
  by_contra hn
  have hb : ({x,D.t v • x} : Set X).Finite := (Set.finite_singleton _).insert _
  obtain ⟨h,hh,hm⟩ := M.move hb hn ((Set.finite_singleton (D.t v)).insert 1)
  have e := D.conj_on h v a
  rw [fixed h hh] at e
  have ne : D.t v • (h • a) ≠ h • a := by
    rw [e]
    exact fun eq => D.f1.mp ha (smul_left_cancel _ eq)
  have no := hm (D.t v) (by simp) 1 (by simp)
  rw [one_smul] at no
  obtain ⟨g,hg,ho⟩ := M.escape (hb.insert _) (no ne) (Set.finite_singleton (D.t v • (h • a)))
  have e' := D.conj_on g v (h • a)
  rw [fixed g (fun b h => hg b (Set.mem_insert_of_mem _ h)),hg _ (Set.mem_insert _ _)] at e'
  exact ho (M.ext _ (Set.mem_singleton_iff.mpr e'.symm))

include M in
private theorem movers_infinite [Infinite V] (hinv : ∀ u, (D.t u)⁻¹ = D.t u)
    {x : X} {v : V} (hv : D.χ x v = 1) : {y : X | D.χ y v = 1}.Infinite := by
  let f := fun u => (D.β v u, D.χ x u)
  obtain ⟨b,hb⟩ := Finite.exists_infinite_fiber f
  let A := f ⁻¹' {b}
  have ha : A.Infinite := Set.infinite_coe_iff.mp hb
  obtain ⟨p,hp⟩ := ha.nonempty
  let r := fun u => u + p + v
  have pp (u) (hu : u ∈ A) : D.β v (r u) = 0 ∧ D.χ x (r u) = 1 := by
    have a : f u = f p := (show f u = b from hu).trans (show f p = b from hp).symm
    have c : D.β v u = D.β v p := congrArg Prod.fst a
    have d : D.χ x u = D.χ x p := congrArg Prod.snd a
    unfold r
    rw [map_add,map_add,c,twice,D.alt,add_zero,D.chi_add M hinv,D.chi_add M hinv,d,
        twice,zero_add,hv]
    exact ⟨rfl,rfl⟩
  let j := fun u => D.t (r u) • x
  have hi : Set.InjOn j A := by
    intro a ha b _ eq
    exact add_right_cancel (add_right_cancel (D.tv_sep M hinv (pp a ha).2 (v:=r b) eq))
  apply (ha.image hi).mono
  rintro _ ⟨u,hu,rfl⟩
  change D.χ (D.t (r u) • x) v = 1
  rw [D.chi_tv M hinv,(pp u hu).1,zero_mul,add_zero,hv]

include M in
private theorem meet [Infinite V] (hinv : ∀ u, (D.t u)⁻¹ = D.t u)
    {x : X} {v w : V} (hv : D.χ x v = 1) (hw : D.β v w = 1) :
    {y : X | D.χ y v = 1 ∧ D.χ y w = 1}.Infinite := by
  intro h
  apply D.movers_infinite M hinv hv
  apply (h.union (h.image (fun a => D.t v • a))).subset
  intro y hy
  change D.χ y v = 1 at hy
  rcases dich (D.χ y w) with e|e
  · right
    refine ⟨D.t v • y,⟨?_,?_⟩,?_⟩
    · rw [D.chi_tv M hinv, D.alt,zero_mul,add_zero,hy]
    · rw [D.chi_tv M hinv, D.symmB w v,hw,e,hy,mul_one,zero_add]
    · exact (congrArg (fun k : G => k • (D.t v • y)) (hinv v).symm).trans (inv_smul_smul _ _)
  · exact Or.inl ⟨hy,e⟩

include M in
/-- No simple geometry has the required movement properties for this group. -/
public theorem obstruction [Infinite V] (hinv : ∀ u, (D.t u)⁻¹ = D.t u) : False := by
  obtain ⟨x,_⟩ := M.infinite Set.finite_empty
  obtain ⟨v,h⟩ := D.find_move M hinv x ⊥ (by simp)
  have hx : D.χ x v = 1 := D.f1.mpr fun he => h (by
    rw [he]
    exact M.ext _ ⟨1,Subgroup.one_mem _,one_smul _ _⟩)
  have vn : v ≠ 0 := by
    obtain ⟨w,hw⟩ := D.finite_witness M hinv x (Set.finite_singleton v)
      (by simpa using D.f1.mp hx)
    have e := hw v rfl
    intro eq
    rw [eq,map_zero,LinearMap.zero_apply] at e
    exact (by decide : (0:F) ≠ 1) e
  obtain ⟨y,hy⟩ := M.infinite ((Set.finite_singleton (D.t v • x)).insert x)
  obtain ⟨u,hu,_⟩ := D.moving_partner M hinv y vn
  obtain ⟨b,hb⟩ := D.nd v vn
  obtain ⟨w,hw,hvw⟩ := both (D.χ y) (D.β v) (D.chi_add M hinv y) (map_add _) u b
    (D.f1.mpr hu) hb
  have hi := D.meet M hinv hx hvw
  obtain ⟨p,hp⟩ := hi.nonempty
  obtain ⟨q,hq,hne⟩ := hi.exists_notMem_finite (Set.finite_singleton p)
  have eq₁ := M.line (D.tv_line M hinv hx hq.1) (D.tv_line M hinv hx hp.1) hne
  have eq₂ := M.line (D.tv_line M hinv hw hq.2) (D.tv_line M hinv hw hp.2) hne
  apply hy
  rw [← eq₁,eq₂]
  exact M.ext _ (by simp)

end TransvectionData
end BST
