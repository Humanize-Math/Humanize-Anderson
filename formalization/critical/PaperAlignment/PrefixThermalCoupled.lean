import PaperAlignment.PrefixThermalRange

/-! Obtain short-time point estimates for all probes and keep the
low-order internal estimates on the very same record. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Method Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance heatCoupledFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 3500

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J L T : ℝ} {q : Plan β} {m : Method q.setup}
  {rates : Contact.Rates} {e : TailRange} {a : Course (Space Ω) m}
  {k j : ℕ}
open OffBall.Source Method.Vary Mass.Force Scan Contact.HeatBudget
open scoped ENNReal

variable [ζ₀ : PrefixWidth]

theorem coupled_window
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ)
    (hm : m.Profiles) (hv : MovingProbes m) :
    ∃ f : ℝ, 0 < f ∧ ∀ {rates : Contact.Rates} {e : TailRange},
      PeelControl W φ q m L B J rates e → e.f = f → e.z ≤ 1 →
      ∃ r : ThermalRange, r.z ≤ 1 ∧ PeelControl_σ W φ q m L B J rates r := by
  obtain ⟨f,hf,hl⟩ := PointCut.heat_link ζ₀.pos ζ₀.bound W φ m L B J hm hv
  refine ⟨f,hf,?_⟩
  intro rates e hp hef hez
  obtain ⟨H,hH,hh⟩ := hl hp hef hez
  obtain ⟨c,hc,hp'⟩ := Arc.band_points hH
  obtain ⟨A,b,hA,hb,h⟩ := AdmissibleRecord.course_kernel
    (W := W) (φ := φ) (L := L) (B := B) (J := J) q
    ζ₀.pos (by linarith only [ζ₀.bound])
  let r : ThermalRange := ⟨⟨1,1,c,zero_lt_one,zero_lt_one,hc⟩,e,hez⟩
  refine ⟨r,le_rfl,?_⟩
  intro K hK
  filter_upwards [h,hp K hK,hh,hp'] with N hm he ho hpt a ha hr g cost j hj x hx hcap hpr
  obtain ⟨lo,pt⟩ := he a ha hr j hj x hx hcap hpr
  have hm₀ := (hm ha hr hj hx).2.1
  refine ⟨lo,pt,?_⟩
  subst N
  exact hpt (short_time x) (Real.exp_pos _) hm₀ (ho rfl hr j hj x hx hcap hpr) K

end Critical.Shield.Alarm.Selection
