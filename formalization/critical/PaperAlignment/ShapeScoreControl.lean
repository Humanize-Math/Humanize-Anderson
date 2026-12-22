import PaperAlignment.ShapeScoreBounds
import PaperAlignment.ShapeMeanControl
import PaperAlignment.ShapeHighObserved

/-! A sequence of violations is allowed to choose a new member of
the segment at every length. The resulting limit equation pays for
the same exclusion and has the same Sobolev constant as at a fixed
profile. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeCommonComplete : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {β B L J κ : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source


namespace PointCut
open Set Alarm.Mass.Force Point.High

open TwoLoop.Return.FinitePart
namespace Look

private theorem routed_extract {K η N : ℝ} (h :
    ¬ ∀ (a : Course (Space Ω) m), a.i.length = N → AdmissibleRecord W φ q m L B J a →
      let g := coupling a.i.strength a.i.ε
      let A := κ * g^2
      ∀ j ≤ a.r.k, ∀ x ∈ a.r.arc j, nearCap a P A g j x → priorSafe a P j →
        Past a P j rates e K → FirstAt a P j x → Above a P j x K η e) :
    ∃ b : Look Ω m, b.N = N ∧ b.FixedCap W φ L B J κ rates e K ∧ η ≤ b.z ∧ b.violation P e := by
  by_contra hn
  apply h
  intro a ha he g A j hj x hx hcap hsafe past first z hz u v hsep
  by_contra hp
  let b : Look Ω m := ⟨a,j,x,u,v,z⟩
  have hh := max_le_iff.mp hz.1
  refine hn ⟨b,ha,⟨he,hj,hx,hcap,hsafe,past,first,⟨hh.2,hz.2⟩,hsep⟩,hh.1,?_⟩
  have heq : (fun ω => (1+b.distance)^16*b.Y ω) =
      fun ω => physicalRoughKernelEnvelope (peeling x) (Real.exp x) (courseField a j x ω) u v := by
    funext ω
    unfold Y distance physicalRoughKernelEnvelope
    dsimp only [b]
    ring
  unfold violation
  simp_rw [show ∀ ω, (1+b.distance)^16*b.Y ω =
    physicalRoughKernelEnvelope (peeling x) (Real.exp x) (courseField a j x ω) u v from
    fun ω => congrFun heq ω]
  exact lt_of_not_ge hp

private theorem route_sequence {H : ℝ}
    (h : ¬ SegmentPositiveFrom W φ ψ m L B J κ rates e H) :
    ∃ (K t : ℝ) (v : ℕ → Look Ω m) (χ : ℕ → UnitTorusMollifier), OnSegment χ φ ψ ∧
      H ≤ K ∧ t ∈ Ioc 0 e.z ∧ Tendsto (fun n => (v n).N) atTop atTop ∧
      Tendsto (fun n => (v n).z) atTop (𝓝 t) ∧
      (∀ n, (v n).Valid W (χ n) L B (max J (max κ 1)) rates e K) ∧
      ∀ n, (v n).violation P e := by
  unfold SegmentPositiveFrom at h
  obtain ⟨K,h⟩ := not_forall.mp h
  obtain ⟨_,h⟩ := _root_.not_imp.mp h
  obtain ⟨hK,h⟩ := _root_.not_imp.mp h
  obtain ⟨η,h⟩ := not_forall.mp h
  obtain ⟨hη,h⟩ := _root_.not_imp.mp h
  have hh (n : ℕ) : ∃ t : ℝ, ∃ ht : t ∈ Icc (0:ℝ) 1, ∃ b : Look Ω m,
      (n:ℝ) ≤ b.N ∧ b.FixedCap W (TwoLoop.Return.FinitePart.segment φ ψ t ht) L B J κ rates e K ∧
      η ≤ b.z ∧ b.violation P e := by
    obtain ⟨N,hN,hs⟩ := frequently_atTop.mp (not_eventually.mp h) n
    by_contra hn
    apply hs
    intro t ht
    by_contra h'
    obtain ⟨b,hb,hb'⟩ := routed_extract h'
    exact hn ⟨t,ht,b,hN.trans_eq hb.symm,hb'⟩
  choose y hy v hn hv hl hp using hh
  have he (n) : (v n).z ∈ Icc η e.z := ⟨hl n,(hv n).window.2⟩
  obtain ⟨t,ht,ρ,hρ,hh⟩ := isCompact_Icc.tendsto_subseq he
  let χ n := TwoLoop.Return.FinitePart.segment φ ψ (y n) (hy n)
  refine ⟨K,t,v ∘ ρ,χ ∘ ρ,fun n => ⟨y _,hy _,rfl⟩,hK,⟨hη.trans_le ht.1,ht.2⟩,?_,hh,
    fun n => (hv (ρ n)).valid,fun n => hp _⟩
  exact (tendsto_atTop_mono hn tendsto_natCast_atTop_atTop).comp hρ.tendsto_atTop

end Look

theorem routed_positive_from (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ)
    (rates : Contact.Rates) (hm : m.Profiles) (hmv : MovingProbes m)
    (hT : TalentiSharpSobolev4) :
    ∃ c > 0, ∀ (J κ : ℝ) (e : TailRange), e.z ≤ 1 → e.c ≤ c →
      ∃ H, SegmentPositiveFrom W φ ψ m L B J κ rates e H := by
  obtain ⟨A,b,_,hb,hk⟩ := AdmissibleRecord.routed_kernel
    (W := W) (L := L) (B := B) q
    (by norm_num : (0:ℝ) < 1/16) (by norm_num)
  have hβ := q.setup.beta
  obtain ⟨c,hc,h⟩ := no_failure (supply P) hT (by norm_num : (0:ℝ) < 1/16)
    (inv_nonneg.mpr hβ.le) hb A (Look.budget_nonneg rates)
  refine ⟨min c (min (β/8) 1),by positivity,?_⟩
  intro J κ e hu he
  obtain ⟨he,h₁,h₂⟩ := (show e.c ≤ c ∧ e.c ≤ β/8 ∧ e.c ≤ 1 by
    simpa only [le_min_iff] using he)
  have hc' : e.c < min (β/4) 3 := lt_min (by linarith only [h₁,hβ]) (by linarith only [h₂])
  obtain ⟨H,_,ha⟩ := Look.vary_observed W φ ψ m L B (max J (max κ 1)) rates hm hmv e hu hc'
  refine ⟨H,?_⟩
  by_contra hn
  obtain ⟨K,t,v,χ,hχ,hK,ht,hN,hz,ho,hw⟩ := Look.route_sequence hn
  obtain ⟨ρ,hρ,w⟩ := ha hχ hK ht hN hz ho
  refine h e.c ⟨e.rate,he⟩ t ⟨ht.1,ht.2.trans hu⟩ (N := fun n => (v (ρ n)).N)
    (z := fun n => (v (ρ n)).z) (Y := fun n => (v (ρ n)).Y)
    (r := fun n => (v (ρ n)).distance) (hN.comp hρ.tendsto_atTop)
    (hz.comp hρ.tendsto_atTop) ?_ w (fun n => hw _)
  filter_upwards [(hN.comp hρ.tendsto_atTop).eventually hk] with n hh
  intro ω
  have hp := ho (ρ n)
  have he := (hh rfl hp.record hp.level hp.arc).2.2 (peeling (v (ρ n)).x)
    (by unfold radiusTime; ring) ω
  exact he _ _



theorem routed_complete_from (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ χ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (rates : Contact.Rates)
    (hm : m.Profiles) (hmv : MovingProbes m) (hT : TalentiSharpSobolev4)
    {d : ℝ} (hd : 0 < d) :
    ∃ c : ℝ, 0 < c ∧ ∀ (J κ : ℝ) (e : TailRange), e.z ≤ 1 → e.c ≤ c →
      ∀ {K₀ : ℝ}, SegmentSmallFrom W φ χ m L B J κ rates e d K₀ →
      ∃ K₁, SegmentPointStepFrom W φ χ m L B J κ rates e K₁ := by
  obtain ⟨c,hc,h⟩ := routed_peel W φ χ m L B rates hmv hd
  obtain ⟨c',hc',h'⟩ := routed_positive_from W φ χ m L B rates hm hmv hT
  refine ⟨min c c',lt_min hc hc',?_⟩
  intro J κ e hu he K₀ small
  obtain ⟨he,he'⟩ := le_min_iff.mp he
  obtain ⟨H,high⟩ := h' J κ e hu he'
  refine ⟨max K₀ H,?_⟩
  intro K hK hk
  obtain ⟨h₀,hH⟩ := max_le_iff.mp hk
  obtain ⟨η,hη,hl⟩ := small K hK h₀
  filter_upwards [h e.strength hK.le,high K hK hH η hη,hl,
    absorb (C := 4+8*countFactor q) hd e.strength,eventually_ge_atTop (2:ℝ)]
    with N hp hh hs hb hN
  intro t₀ ht₀ a ha ho g A j hj x hx hcap hsafe past first z hz u v hsep
  subst N
  rcases le_total η z with ht|ht
  · exact hh ht₀ a rfl ho j hj x hx hcap hsafe past first z ⟨max_le ht hz.1,hz.2⟩ u v hsep
  obtain ⟨s⟩ := exists_cut (a := a) hN hj hx
  have hn : 1 ≤ a.i.length := by linarith
  have hr : s.Remainder W (segment φ χ t₀ ht₀) e.f (min η e.z) K d := by
    intro w hw hw' u' v' hsep'
    have h₀ := hs ht₀ a rfl ho j hj x hx hcap hsafe past first s hw hw' u' v' hsep'
    exact (h₀.paid ((threshold e.strength hn).trans_le hw) hn hj hx).trans
      ((hb hw).trans (le_mul_of_one_le_left (Real.exp_pos _).le (by norm_num)))
  have hb' := hp ht₀ rfl ho hj hsafe past.orders hx first ((min_le_right η e.z).trans hu) s hr
  exact (hb' z ⟨hz.1,le_min ht hz.2⟩ u v hsep).trans (Real.exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he a.i.length_pos.le)
      (sq_nonneg _))))


end PointCut

namespace MeanPath

theorem stable_segment (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ χ : UnitTorusMollifier) (m : Method q.setup) (L : ℝ) (hl : 0 ≤ L+1)
    (hP : m.Profiles) (hv : MovingProbes m) (hb : 0 < B) (hT : TalentiSharpSobolev4) :
    ∀ᶠ l in atTop, ∃ e : TailRange, ∀ J κ : ℝ, SegmentPeelControl W φ χ q m L B J κ (rateAt l) e := by
  obtain ⟨D,_,h⟩ := segment_uniform_pair_step W φ χ m L hP hv hb
    (segment_mass W φ χ m L B hP hv)
  filter_upwards [eventually_ge_atTop D] with l hD

  obtain ⟨c,hc,he⟩ := PointCut.routed_complete_from W φ χ m L B (rateAt l)
    hP hv hT zero_lt_one
  let e : TailRange := ⟨1,1,c,zero_lt_one,zero_lt_one,hc⟩
  have hu : e.z ≤ 1 := le_rfl
  refine ⟨e,?_⟩
  intro J κ
  obtain ⟨_,_,hs⟩ := PointCut.segment_small_from W φ χ m L B J κ e hP hv hl hb hu zero_lt_one
  obtain ⟨_,hp⟩ := he J κ e hu le_rfl (hs _)
  have ht := PointCut.segment_control_from (segment_first W φ χ m L J κ _ hP hv hb hu)
    hp (h J κ _ e (hD.trans (le_max_right _ _)) hu)
  exact ht

theorem stable_prefix (h : ∀ J κ : ℝ, SegmentPeelControl W φ ψ q m L B J κ rates e) :
    ∃ e' : TailRange, ∀ J κ : ℝ, SegmentPrefixControl W φ ψ q m L B J κ rates e' := by
  obtain ⟨e',K,hK,hp⟩ := routed_peel_near W q L B e
  refine ⟨e',fun J κ K' _ => ?_⟩
  filter_upwards [h J κ K hK,hp] with N hn hn'
  intro t₀ ht₀ a ha he g A j hj x hx hcap hprior
  obtain ⟨ho,hh⟩ := hn ht₀ a ha he j hj x hx hcap hprior
  exact ⟨ho,hn' ha he hj hx hh K'⟩


end MeanPath
end Critical.Shield.Method
end
