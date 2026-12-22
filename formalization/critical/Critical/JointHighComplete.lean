import Critical.JointHighObserved
import Critical.JointCellInduction

/-! Uniform point estimates above the small-height region. The
positive-height branch pays for all of its own exclusions. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source


namespace PointCut
open Set Alarm.Mass.Force Point.High


def PositiveFrom (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ)
    (rates : Contact.Rates) (e : TailRange) (H : ℝ) : Prop :=
  ∀ K > 0, H ≤ K → ∀ η > 0, ∀ᶠ N in atTop, ∀ (a : Course (Space Ω) m), a.i.length = N →
    AdmissibleRecord W φ q m L B J a →
    let g := coupling a.i.strength a.i.ε
    let A := rates.height φ β J * g^2
    ∀ j ≤ a.r.k, ∀ x ∈ a.r.arc j, nearCap a P A g j x → priorSafe a P j →
      Past a P j rates e K → FirstAt a P j x → Above a P j x K η e


namespace Look

private theorem extract_large {K η N : ℝ} (h :
    ¬ ∀ (a : Course (Space Ω) m), a.i.length = N → AdmissibleRecord W φ q m L B J a →
      let g := coupling a.i.strength a.i.ε
      let A := rates.height φ β J * g^2
      ∀ j ≤ a.r.k, ∀ x ∈ a.r.arc j, nearCap a P A g j x → priorSafe a P j →
        Past a P j rates e K → FirstAt a P j x → Above a P j x K η e) :
    ∃ b : Look Ω m, b.N = N ∧ b.Valid W φ L B J rates e K ∧ η ≤ b.z ∧ b.violation P e := by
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

private theorem sequence_large {H : ℝ} (h : ¬ PositiveFrom W φ m L B J rates e H) :
    ∃ (K t : ℝ) (v : ℕ → Look Ω m), H ≤ K ∧ t ∈ Ioc 0 e.z ∧
      Tendsto (fun n => (v n).N) atTop atTop ∧ Tendsto (fun n => (v n).z) atTop (𝓝 t) ∧
      (∀ n, (v n).Valid W φ L B J rates e K) ∧ ∀ n, (v n).violation P e := by
  unfold PositiveFrom at h
  obtain ⟨K,h⟩ := not_forall.mp h
  obtain ⟨_,h⟩ := _root_.not_imp.mp h
  obtain ⟨hK,h⟩ := _root_.not_imp.mp h
  obtain ⟨η,h⟩ := not_forall.mp h
  obtain ⟨hη,h⟩ := _root_.not_imp.mp h
  have hh (n : ℕ) : ∃ b : Look Ω m, (n:ℝ) ≤ b.N ∧ b.Valid W φ L B J rates e K ∧
      η ≤ b.z ∧ b.violation P e := by
    obtain ⟨N,hN,hs⟩ := frequently_atTop.mp (not_eventually.mp h) n
    obtain ⟨b,hb,hb'⟩ := extract_large hs
    exact ⟨b,hN.trans_eq hb.symm,hb'⟩
  choose v hn hv hl hp using hh
  have he (n) : (v n).z ∈ Icc η e.z := ⟨hl n,(hv n).window.2⟩
  obtain ⟨t,ht,ρ,hρ,hh⟩ := isCompact_Icc.tendsto_subseq he
  refine ⟨K,t,v ∘ ρ,hK,⟨hη.trans_le ht.1,ht.2⟩,?_,hh,fun n => hv _,fun n => hp _⟩
  exact (tendsto_atTop_mono hn tendsto_natCast_atTop_atTop).comp hρ.tendsto_atTop


end Look

theorem positive_from (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ)
    (rates : Contact.Rates) (hm : m.Profiles) (hmv : MovingProbes m)
    (hT : TalentiSharpSobolev4) :
    ∃ c > 0, ∀ e : TailRange, e.z ≤ 1 → e.c ≤ c →
      ∃ H, PositiveFrom W φ m L B J rates e H := by
  obtain ⟨A,b,_,hb,hk⟩ := AdmissibleRecord.course_kernel
    (W := W) (φ := φ) (L := L) (B := B) (J := J) q
    (by norm_num : (0:ℝ) < 1/16) (by norm_num)
  have hβ := q.setup.beta
  obtain ⟨c,hc,h⟩ := no_failure (supply P) hT (by norm_num : (0:ℝ) < 1/16)
    (inv_nonneg.mpr hβ.le) hb A (Look.budget_nonneg rates)
  refine ⟨min c (min (β/8) 1),by positivity,?_⟩
  intro e hu he
  obtain ⟨he,h₁,h₂⟩ := (show e.c ≤ c ∧ e.c ≤ β/8 ∧ e.c ≤ 1 by
    simpa only [le_min_iff] using he)
  have hc' : e.c < min (β/4) 3 := lt_min (by linarith only [h₁,hβ]) (by linarith only [h₂])
  obtain ⟨H,_,ha⟩ := Look.observed W φ m L B J rates hm hmv e hu hc'
  refine ⟨H,?_⟩
  by_contra hn
  obtain ⟨K,t,v,hK,ht,hN,hz,ho,hw⟩ := Look.sequence_large hn
  obtain ⟨ρ,hρ,w⟩ := ha hK ht hN hz ho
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


open OffBall

theorem complete_from (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ) (rates : Contact.Rates)
    (hm : m.Profiles) (hmv : MovingProbes m) (hT : TalentiSharpSobolev4)
    {d : ℝ} (hd : 0 < d) :
    ∃ c : ℝ, 0 < c ∧ ∀ e : TailRange, e.z ≤ 1 → e.c ≤ c →
      ∀ {K₀ : ℝ}, SmallFrom W φ m L B J rates e d K₀ →
      ∃ K₁, PointStepFrom W φ m L B J rates e K₁ := by
  obtain ⟨c,hc,h⟩ := peel W φ m L B J rates hmv hd
  obtain ⟨c',hc',h'⟩ := positive_from W φ m L B J rates hm hmv hT
  refine ⟨min c c',lt_min hc hc',?_⟩
  intro e hu he K₀ small
  obtain ⟨he,he'⟩ := le_min_iff.mp he
  obtain ⟨H,high⟩ := h' e hu he'
  refine ⟨max K₀ H,?_⟩
  intro K hK hk
  obtain ⟨h₀,hH⟩ := max_le_iff.mp hk
  obtain ⟨η,hη,hl⟩ := small K hK h₀
  filter_upwards [h e.strength hK.le,high K hK hH η hη,hl,
    absorb (C := 4+8*countFactor q) hd e.strength,eventually_ge_atTop (2:ℝ)]
    with N hp hh hs hb hN
  intro a ha ho g A j hj x hx hcap hsafe past first z hz u v hsep
  subst N
  rcases le_total η z with ht|ht
  · exact hh a rfl ho j hj x hx hcap hsafe past first z ⟨max_le ht hz.1,hz.2⟩ u v hsep
  obtain ⟨s⟩ := exists_cut (a := a) hN hj hx
  have hn : 1 ≤ a.i.length := by linarith
  have hr : s.Remainder W φ e.f (min η e.z) K d := by
    intro w hw hw' u' v' hsep'
    have h₀ := hs a rfl ho j hj x hx hcap hsafe past first s hw hw' u' v' hsep'
    exact (h₀.paid ((threshold e.strength hn).trans_le hw) hn hj hx).trans
      ((hb hw).trans (le_mul_of_one_le_left (Real.exp_pos _).le (by norm_num)))
  have hb' := hp rfl ho hj hsafe past.orders hx first ((min_le_right η e.z).trans hu) s hr
  exact (hb' z ⟨hz.1,le_min ht hz.2⟩ u v hsep).trans (Real.exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he a.i.length_pos.le)
      (sq_nonneg _))))


end PointCut
end Critical.Shield.Method
