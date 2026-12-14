import Mathlib.Tactic.Linarith
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

namespace FixedMass

open Set
open scoped Topology

/-- A path that has reached either inner barrier retains its sign as long as it
has stayed in the outer band. Time includes the inserted interpolation intervals. -/
structure PathBarrier (a : ℝ → ℝ) (T h : ℝ) : Prop where
  positive : ∀ {s t : ℝ}, s ∈ Icc 0 t → t ∈ Icc 0 T →
    (∀ u ∈ Icc 0 t, |a u| ≤ 2 * h) → h ≤ a s → 0 < a t
  negative : ∀ {s t : ℝ}, s ∈ Icc 0 t → t ∈ Icc 0 T →
    (∀ u ∈ Icc 0 t, |a u| ≤ 2 * h) → a s ≤ -h → a t < 0

/-- The first time a continuous path reaches a level above its starting value. -/
private theorem first_level {f : ℝ → ℝ} (hf : Continuous f) {s t b : ℝ}
    (hst : s ≤ t) (hstart : f s < b) (hend : b ≤ f t) :
    ∃ u ∈ Icc s t, f u = b ∧ ∀ v ∈ Icc s u, f v ≤ b := by
  classical
  let hits := Icc s t ∩ {v | f v = b}
  have hclosed : IsClosed {v | f v = b} := isClosed_eq hf continuous_const
  have hcompact : IsCompact hits := isCompact_Icc.inter_right hclosed
  have hit {w : ℝ} (hsw : s ≤ w) (hw : b ≤ f w) :=
    intermediate_value_Icc hsw hf.continuousOn ⟨hstart.le, hw⟩
  obtain ⟨v, hvt, hv⟩ := hit hst hend
  obtain ⟨u, hu, hleast⟩ := hcompact.exists_isLeast ⟨v, hvt, hv⟩
  refine ⟨u, hu.1, hu.2, ?_⟩
  intro w hw
  by_contra! hbad
  obtain ⟨x, hxw, hx⟩ := hit hw.1 hbad.le
  have hxlt : x < w := lt_of_le_of_ne hxw.2 (fun heq => by
    rw [heq] at hx
    exact hbad.ne' hx)
  have hxu : u ≤ x := hleast ⟨⟨hxw.1, hxw.2.trans (hw.2.trans hu.1.2)⟩, hx⟩
  exact (not_lt_of_ge hxu) (hxlt.trans_le hw.2)

/-- The outward drift and total inserted-interval loss can be expressed as a
retreat budget between endpoints of a segment inside either outward region.
This estimate implies the sign barrier needed by the shooting argument. -/
theorem pathBarrier_of_prefix_retreat {a : ℝ → ℝ} {T h : ℝ} (ha : Continuous a)
    (hh : 0 < h)
    (retreat : ∀ (σ : ℝ), (σ = 1 ∨ σ = -1) → ∀ {s t : ℝ},
      s ∈ Icc 0 t → t ∈ Icc 0 T →
      (∀ u ∈ Icc 0 t, |a u| ≤ 2*h) →
      (∀ u ∈ Icc s t, σ * a u ∈ Icc (h / 2) (2 * h)) →
      σ * a s - σ * a t < h / 2) : PathBarrier a T h := by
  classical
  have sign_bound (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) {s t : ℝ}
      (hs : s ∈ Icc 0 t) (ht : t ∈ Icc 0 T)
      (hband : ∀ u ∈ Icc 0 t, |a u| ≤ 2 * h) (hreach : h ≤ σ * a s) :
      h / 2 < σ * a t := by
    by_contra! hbad
    obtain ⟨w, hw, hlevel, hprefix⟩ := first_level
      ((continuous_const.mul ha).neg : Continuous (fun u => -(σ * a u)))
      hs.2 (show -(σ * a s) < -(h / 2) by linarith) (neg_le_neg hbad)
    have hinside : ∀ u ∈ Icc s w, σ * a u ∈ Icc (h / 2) (2 * h) := by
      intro u hu
      refine ⟨neg_le_neg_iff.mp (hprefix u hu), ?_⟩
      have hbound := hband u ⟨hs.1.trans hu.1, hu.2.trans hw.2⟩
      rcases hσ with rfl | rfl
      · simpa only [one_mul] using (le_abs_self (a u)).trans hbound
      · simpa only [neg_one_mul] using (neg_le_abs (a u)).trans hbound
    have hretreat := retreat σ hσ ⟨hs.1, hw.1⟩
      ⟨hs.1.trans hw.1, hw.2.trans ht.2⟩ (fun u hu ↦ hband u ⟨hu.1,hu.2.trans hw.2⟩) hinside
    linarith
  constructor
  · intro s t hs ht hband hreach
    have hp := sign_bound 1 (Or.inl rfl) hs ht hband (by simpa using hreach)
    simp only [one_mul] at hp
    linarith
  · intro s t hs ht hband hreach
    have hp := sign_bound (-1) (Or.inr rfl) hs ht hband (by simpa using neg_le_neg hreach)
    simp only [neg_one_mul] at hp
    linarith

theorem pathBarrier_of_retreat {a : ℝ → ℝ} {T h : ℝ} (ha : Continuous a)
    (hh : 0 < h)
    (retreat : ∀ (σ : ℝ), (σ = 1 ∨ σ = -1) → ∀ {s t : ℝ},
      s ∈ Icc 0 t → t ∈ Icc 0 T →
      (∀ u ∈ Icc s t, σ * a u ∈ Icc (h / 2) (2 * h)) →
      σ * a s - σ * a t < h / 2) : PathBarrier a T h :=
  pathBarrier_of_prefix_retreat ha hh (fun σ hσ {_ _} hs ht _ hInside ↦ retreat σ hσ hs ht hInside)


private def positiveBranch {X : Type*} (a : X → ℝ → ℝ) (T h : ℝ) : Set X :=
  {c | ∃ t ∈ Icc 0 T, (h < a c t ∨ (t = T ∧ 0 < a c t)) ∧
    ∀ s ∈ Icc 0 t, -h < a c s}

private theorem isOpen_positiveBranch {X : Type*} [TopologicalSpace X]
    {a : X → ℝ → ℝ} {T h : ℝ} (ha : Continuous (Function.uncurry a)) :
    IsOpen (positiveBranch a T h) := by
  rw [isOpen_iff_eventually]
  intro c hc
  obtain ⟨t, ht, hvalue, hprefix⟩ := hc
  let wide : Set (X × ℝ) := {p | -h < a p.1 p.2}
  have hwide : IsOpen wide := isOpen_lt continuous_const ha
  have hslice : ({c} : Set X) ×ˢ Icc 0 t ⊆ wide := by
    rintro ⟨d, s⟩ ⟨hd, hs⟩
    have hd' : d = c := hd
    subst d
    exact hprefix s hs
  obtain ⟨U, V, hU, _, hcU, hsub, huv⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hwide hslice
  have hnear : ∀ᶠ d in 𝓝 c, ∀ s ∈ Icc 0 t, -h < a d s := by
    filter_upwards [hU.mem_nhds (hcU (mem_singleton c))] with d hd s hs
    exact huv (show (d, s) ∈ U ×ˢ V from ⟨hd, hsub hs⟩)
  have hat : Continuous (fun d => a d t) := ha.comp (continuous_id.prodMk continuous_const)
  rcases hvalue with hvalue | ⟨htT, hvalue⟩
  · filter_upwards [(isOpen_lt continuous_const hat).mem_nhds hvalue, hnear] with d hd hp
    exact ⟨t, ht, Or.inl hd, hp⟩
  · filter_upwards [(isOpen_lt continuous_const hat).mem_nhds hvalue, hnear] with d hd hp
    exact ⟨t, ht, Or.inr ⟨htT, hd⟩, hp⟩

private theorem shooting_branches_disjoint {X : Type*} {a : X → ℝ → ℝ} {T h : ℝ} :
    Disjoint (positiveBranch a T h) (positiveBranch (fun c t => -a c t) T h) := by
  rw [Set.disjoint_left]
  intro c hpos hneg
  obtain ⟨s, hs, hv, hp⟩ := hpos
  obtain ⟨t, ht, hw, hn⟩ := hneg
  dsimp only at hw hn
  rcases le_total s t with hst | hts
  · rcases hv with hv | ⟨hsT, hv⟩
    · linarith [hn s ⟨hs.1, hst⟩]
    · have hEq : s = t := le_antisymm hst (hsT ▸ ht.2)
      subst t
      rcases hw with hw | ⟨_, hw⟩
      · linarith [hp s ⟨hs.1, le_rfl⟩]
      · linarith
  · rcases hw with hw | ⟨htT, hw⟩
    · linarith [hp t ⟨ht.1, hts⟩]
    · have hEq : t = s := le_antisymm hts (htT ▸ hs.2)
      subst s
      rcases hv with hv | ⟨_, hv⟩
      · linarith [hn t ⟨ht.1, le_rfl⟩]
      · linarith

/-- Counterterm shooting on a connected parameter interval. The barrier is only
required up to the first exit, so the estimate imposes no conditions on the
outer part of paths belonging to parameters that are discarded. -/
theorem exists_tuned_parameter {a : ℝ → ℝ → ℝ} {T h cMin cMax : ℝ}
    (hh : 0 < h) (hT : 0 ≤ T) (hc : cMin ≤ cMax)
    (ha : Continuous (Function.uncurry a))
    (hleft : h < a cMin 0) (hright : a cMax 0 < -h)
    (hbarrier : ∀ c ∈ Icc cMin cMax, PathBarrier (a c) T h) :
    ∃ c ∈ Icc cMin cMax, a c T = 0 ∧ ∀ t ∈ Icc 0 T, |a c t| < h := by
  classical
  let P := positiveBranch a T h
  let N := positiveBranch (fun c t => -a c t) T h
  have hP : IsOpen P := isOpen_positiveBranch ha
  have hN : IsOpen N := isOpen_positiveBranch ha.neg
  have hdis : Disjoint P N := shooting_branches_disjoint
  have hzero : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hleftP : cMin ∈ P := by
    refine ⟨0, hzero, Or.inl hleft, ?_⟩
    intro s hs
    have hs0 : s = 0 := le_antisymm hs.2 hs.1
    subst s
    linarith
  have hrightN : cMax ∈ N := by
    refine ⟨0, hzero, Or.inl (show h < -a cMax 0 by linarith), ?_⟩
    intro s hs
    have hs0 : s = 0 := le_antisymm hs.2 hs.1
    subst s
    change -h < -a cMax 0
    linarith
  have hnot_cover : ¬ Icc cMin cMax ⊆ P ∪ N := by
    intro hcover
    have hsep : Icc cMin cMax ∩ (P ∩ N) = ∅ := by
      rw [Set.disjoint_iff_inter_eq_empty.mp hdis, inter_empty]
    rcases (isPreconnected_iff_subset_of_disjoint.mp isPreconnected_Icc) P N
      hP hN hcover hsep with h | h
    · exact (Set.disjoint_left.mp hdis) (h ⟨hc, le_rfl⟩) hrightN
    · exact (Set.disjoint_left.mp hdis) hleftP (h ⟨le_rfl, hc⟩)
  obtain ⟨c, hcI, hcPN⟩ := not_subset.mp hnot_cover
  have hcP : c ∉ P := fun H => hcPN (Or.inl H)
  have hcN : c ∉ N := fun H => hcPN (Or.inr H)
  have hac : Continuous (a c) := ha.comp (continuous_const.prodMk continuous_id)
  have hbar := hbarrier c hcI
  have hstart : |a c 0| ≤ h := by
    rw [abs_le]
    constructor
    · by_contra! H
      apply hcN
      refine ⟨0, hzero, Or.inl (show h < -a c 0 by linarith), ?_⟩
      intro s hs
      have hs0 : s = 0 := le_antisymm hs.2 hs.1
      subst s
      change -h < -a c 0
      linarith
    · by_contra! H
      apply hcP
      refine ⟨0, hzero, Or.inl H, ?_⟩
      intro s hs
      have hs0 : s = 0 := le_antisymm hs.2 hs.1
      subst s
      linarith
  have hband (t : ℝ) (ht : t ∈ Icc 0 T) : |a c t| ≤ 2 * h := by
    by_contra! H
    obtain ⟨u, hu, huz, hup⟩ := first_level hac.abs ht.1
      (show |a c 0| < 2 * h by linarith) H.le
    have huT : u ∈ Icc 0 T := ⟨hu.1, hu.2.trans ht.2⟩
    rcases abs_choice (a c u) with hva | hva
    · have hu_pos : a c u = 2 * h := hva ▸ huz
      apply hcP
      refine ⟨u, huT, Or.inl (by linarith), ?_⟩
      intro s hs
      by_contra! hsneg
      linarith [hbar.negative hs huT hup hsneg]
    · have hu_neg : -a c u = 2 * h := hva ▸ huz
      apply hcN
      refine ⟨u, huT, Or.inl (show h < -a c u by linarith), ?_⟩
      intro s hs
      change -h < -a c s
      by_contra! hspos
      have hreach : h ≤ a c s := by linarith
      linarith [hbar.positive hs huT hup hreach]
  have hTmem : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  have hTband : ∀ t ∈ Icc 0 T, |a c t| ≤ 2 * h := hband
  have hfinal : a c T = 0 := by
    rcases lt_trichotomy (a c T) 0 with hneg | heq | hpos
    · exfalso
      apply hcN
      refine ⟨T, hTmem, Or.inr ⟨rfl, neg_pos.mpr hneg⟩, ?_⟩
      intro s hs
      change -h < -a c s
      by_contra! hspos
      have hreach : h ≤ a c s := by linarith
      linarith [hbar.positive hs hTmem hTband hreach]
    · exact heq
    · exfalso
      apply hcP
      refine ⟨T, hTmem, Or.inr ⟨rfl, hpos⟩, ?_⟩
      intro s hs
      by_contra! hsneg
      linarith [hbar.negative hs hTmem hTband hsneg]
  refine ⟨c, hcI, hfinal, fun t ht => abs_lt.mpr ⟨?_, ?_⟩⟩
  · by_contra! hneg
    linarith [hbar.negative ht hTmem hTband hneg]
  · by_contra! hpos
    linarith [hbar.positive ht hTmem hTband hpos]

/-- The mean is only required to be jointly continuous on the parameter
and time rectangle that is searched by the shooting argument. -/
theorem exists_tuned_parameter_of_continuousOn {a : ℝ → ℝ → ℝ} {T h cMin cMax : ℝ}
    (hh : 0 < h) (hT : 0 ≤ T) (hc : cMin ≤ cMax)
    (ha : ContinuousOn (Function.uncurry a) (Icc cMin cMax ×ˢ Icc 0 T))
    (hleft : h < a cMin 0) (hright : a cMax 0 < -h)
    (hbarrier : ∀ c ∈ Icc cMin cMax, PathBarrier (a c) T h) :
    ∃ c ∈ Icc cMin cMax, a c T = 0 ∧ ∀ t ∈ Icc 0 T, |a c t| < h := by
  let clip (lo hi x : ℝ) := max lo (min hi x)
  have hClip {lo hi : ℝ} (h : lo ≤ hi) (x : ℝ) : clip lo hi x ∈ Icc lo hi :=
    ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩
  have hSame {lo hi x : ℝ} (hx : x ∈ Icc lo hi) : clip lo hi x = x := by
    simp only [clip, min_eq_right hx.2, max_eq_right hx.1]
  let b (c t : ℝ) := a (clip cMin cMax c) (clip 0 T t)
  let G (p : ℝ × ℝ) := (clip cMin cMax p.1,clip 0 T p.2)
  have hG : Continuous G := (continuous_const.max (continuous_const.min continuous_fst)).prodMk
    (continuous_const.max (continuous_const.min continuous_snd))
  have hMap (p : ℝ × ℝ) : G p ∈ Icc cMin cMax ×ˢ Icc 0 T := ⟨hClip hc p.1,hClip hT p.2⟩
  have hb : Continuous (Function.uncurry b) := ha.comp_continuous hG hMap
  have hEq {c t : ℝ} (hc : c ∈ Icc cMin cMax) (ht : t ∈ Icc 0 T) : b c t = a c t := by
    simp only [b, hSame hc, hSame ht]
  have hLeft : h < b cMin 0 := by rwa [hEq ⟨le_rfl,hc⟩ ⟨le_rfl,hT⟩]
  have hRight : b cMax 0 < -h := by rwa [hEq ⟨hc,le_rfl⟩ ⟨le_rfl,hT⟩]
  have hBarrier (c : ℝ) (hc : c ∈ Icc cMin cMax) : PathBarrier (b c) T h := by
    have h := hbarrier c hc
    constructor
    · intro s t hs ht hBand hReach
      rw [hEq hc ht]
      apply h.positive hs ht (fun u hu ↦ (hEq hc ⟨hu.1,hu.2.trans ht.2⟩) ▸ hBand u hu)
      rwa [← hEq hc ⟨hs.1,hs.2.trans ht.2⟩]
    · intro s t hs ht hBand hReach
      rw [hEq hc ht]
      apply h.negative hs ht (fun u hu ↦ (hEq hc ⟨hu.1,hu.2.trans ht.2⟩) ▸ hBand u hu)
      rwa [← hEq hc ⟨hs.1,hs.2.trans ht.2⟩]
  obtain ⟨c,hc,hEnd,hBand⟩ := exists_tuned_parameter hh hT hc hb hLeft hRight hBarrier
  exact ⟨c,hc,(hEq hc ⟨hT,le_rfl⟩).symm.trans hEnd,fun t ht ↦ by
    simpa only [hEq hc ht] using hBand t ht⟩

end FixedMass
