import PaperAlignment.ShapeHighBounds
import PaperAlignment.ShapeHighObserved

/-! A sequence of violations is allowed to choose a new member of
the segment at every length. The resulting limit equation pays for
the same exclusion and has the same Sobolev constant as at a fixed
profile. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeHighComplete : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

private theorem fixed_extract {K η N : ℝ} (h :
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

private theorem varying_sequence {H : ℝ}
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
    obtain ⟨b,hb,hb'⟩ := fixed_extract h'
    exact hn ⟨t,ht,b,hN.trans_eq hb.symm,hb'⟩
  choose y hy v hn hv hl hp using hh
  have he (n) : (v n).z ∈ Icc η e.z := ⟨hl n,(hv n).window.2⟩
  obtain ⟨t,ht,ρ,hρ,hh⟩ := isCompact_Icc.tendsto_subseq he
  let χ n := TwoLoop.Return.FinitePart.segment φ ψ (y n) (hy n)
  refine ⟨K,t,v ∘ ρ,χ ∘ ρ,fun n => ⟨y _,hy _,rfl⟩,hK,⟨hη.trans_le ht.1,ht.2⟩,?_,hh,
    fun n => (hv (ρ n)).valid,fun n => hp _⟩
  exact (tendsto_atTop_mono hn tendsto_natCast_atTop_atTop).comp hρ.tendsto_atTop

end Look

theorem segment_positive_from (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (L B J κ : ℝ)
    (rates : Contact.Rates) (hm : m.Profiles) (hmv : MovingProbes m)
    (hT : TalentiSharpSobolev4) :
    ∃ c > 0, ∀ e : TailRange, e.z ≤ 1 → e.c ≤ c →
      ∃ H, SegmentPositiveFrom W φ ψ m L B J κ rates e H := by
  obtain ⟨A,b,_,hb,hk⟩ := AdmissibleRecord.shared_kernel
    (W := W) (L := L) (B := B) (J := max J (max κ 1)) q
    (by norm_num : (0:ℝ) < 1/16) (by norm_num)
  have hβ := q.setup.beta
  obtain ⟨c,hc,h⟩ := no_failure (supply P) hT (by norm_num : (0:ℝ) < 1/16)
    (inv_nonneg.mpr hβ.le) hb A (Look.budget_nonneg rates)
  refine ⟨min c (min (β/8) 1),by positivity,?_⟩
  intro e hu he
  obtain ⟨he,h₁,h₂⟩ := (show e.c ≤ c ∧ e.c ≤ β/8 ∧ e.c ≤ 1 by
    simpa only [le_min_iff] using he)
  have hc' : e.c < min (β/4) 3 := lt_min (by linarith only [h₁,hβ]) (by linarith only [h₂])
  obtain ⟨H,_,ha⟩ := Look.vary_observed W φ ψ m L B (max J (max κ 1)) rates hm hmv e hu hc'
  refine ⟨H,?_⟩
  by_contra hn
  obtain ⟨K,t,v,χ,hχ,hK,ht,hN,hz,ho,hw⟩ := Look.varying_sequence hn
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


end PointCut
end Critical.Shield.Method
end
