import Critical.TransitHeatFarPair
import Critical.TransitHeatRarePower

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatFarTaxInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Shot
variable {Y : Type} [MeasurableSpace Y] {δ : ℝ}
  (a b : Contact Y δ) (z : Y)


open Backheat Room
variable {μ : Measure Y} {T : Y → UnitTorusOperator}

open Classical in
theorem split_local [IsFiniteMeasure μ] (hμ : μ.real univ ≤ 1) (hk : 0 ≤ K) (hp : PulseWeight 1 K)
    (hs : a.S ≤ 1)
    {C D H L ρ : ℝ} (hc : 0 ≤ C) (hd : 0 ≤ D) (hh : 0 ≤ H)
    {bad : Set Y} (hb : MeasurableSet bad) (ht : AEStronglyMeasurable T μ)
    (he : Cost (μ.restrict bad) (fun z => ‖T z‖^2) C)
    (x : UnitTorus × UnitTorus) {close : Prop}
    (hg : District (μ.restrict badᶜ) (fun z => power a (T z) x) close D H ρ)
    {g : Y → ℝ} (hm : AEStronglyMeasurable g μ) (hn : ∀ z, 0 ≤ g z)
    (hl : 0 ≤ L) (hf : eLpNorm g 16 μ ≤ ENNReal.ofReal L) :
    Integrable (fun z => g z * reading a (T z) x) μ ∧
      (∫ z, g z * reading a (T z) x ∂μ) ≤
        L*(K^2*C+2*D) + if close then L*H*ρ^(15/16:ℝ) else 0 := by
  let f z := reading a (T z) x
  have hm' : AEStronglyMeasurable f μ := by
    have hu : Continuous (fun R : UnitTorusOperator => reading a R x) := by
      unfold Backheat.reading
      exact continuous_const.mul (continuous_const.inner
        (continuous_id.clm_apply continuous_const)).norm
    exact hu.comp_aestronglyMeasurable ht
  have hn' (z) : 0 ≤ f z := reading_nonneg _ _ _
  have hc' : (μ.restrict badᶜ).real univ ≤ 1 :=
    (ENNReal.toReal_mono (measure_ne_top μ _) (Measure.restrict_le_self _)).trans hμ
  have hD' : District (μ.restrict badᶜ) (fun z => f z^2) close D H ρ := by
    simpa only [f,reading_sq] using hg
  obtain ⟨hi,hj⟩ := hD'.collect hc' (hm'.mono_measure Measure.restrict_le_self)
    (hm.mono_measure Measure.restrict_le_self) hn' hn hl hd hh
    ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans hf)
  have he' := District.weighted hμ (Measure.restrict_le_self (s:=bad)) hm hl hf
  obtain ⟨hi',hj'⟩ := District.paid (hm'.mono_measure Measure.restrict_le_self)
    (hm.mono_measure Measure.restrict_le_self) hn' hn hl (show 0 ≤ K^2*C by positivity) he'
    ⟨_,bill_scale he (K^2),.of_forall fun z => by
      rw [← mul_pow]; exact pow_le_pow_left₀ (hn' z) (reading_bound a hk hp hs _ _) _⟩
  have hI := hi'.add_measure hi
  rw [Measure.restrict_add_restrict_compl hb] at hI
  refine ⟨hI,?_⟩
  rw [← integral_add_compl hb hI]
  exact (add_le_add hj' hj).trans_eq (by ring)

end Gauge.Shot
end Critical.Shield.Method.Vary
