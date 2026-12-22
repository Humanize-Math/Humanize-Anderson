import Critical.MovingGridComplete
import PaperAlignment.FractionBoard
import PaperAlignment.AmplitudeBank

/-! Selection on the actual probes. The trial is uniform over the interior
and the two endpoints. The tensor equation requires no scalar symmetry. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance fractionFullFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1550000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

open Method.MeanPath Method.Vary

open Alarm.Selection

variable [StandardBorelSpace Ω] [Nonempty Ω]


theorem paper_fraction_trial :
    ∀ᶠ β in 𝓝[>] (0:ℝ), ∀ᶠ B in atTop, ∃ (q : Seed.Plan β) (m : Method q.setup),
      β ≤ 1/100000000 ∧ β ≤ 10*q.δ ∧ q.δ ≤ β ∧ Nonempty (Alarm.Family m) ∧
      103 < m.H ∧ m.ReadyBasis φ (2+1) B ∧
      Amplitude.SymmetricProbes m ∧
      (Amplitude.SymmetricKernel φ → Amplitude.SymmetricKernel m.d.φ) ∧
      Gauge.Board.FullFractions W φ m B := by
  have hT := FixedMass.talenti_sharp_sobolev_four
  filter_upwards [Alarm.Selection.parameters
    (by norm_num : (0:ℝ) < 1/100) (by norm_num) (by norm_num : (0:ℝ) < 1/20000)
    (by norm_num)] with β p
  filter_upwards [p.sensorSetup φ W,p.restart_cover φ W hT,Gauge.exists_large (β:=β) W φ,
    eventually_gt_atTop (0:ℝ)] with B hs hr hg hb
  obtain ⟨l⟩ := Alarm.Direct.exists_list
  obtain ⟨n,⟨hc,_⟩,hr⟩ := ((calibrated_heat φ W p hT le_rfl hb l).and (hr l)).exists
  let q := p.heatSeed φ W B
  let m := p.heatCandidate φ W B l n
  have hh : 103 < m.H := by unfold m; rw [hc.score]; norm_num
  have hδ : q.δ ≤ β := hc.gap.le
  obtain ⟨family⟩ := hc.family
  have hM := hg q m hc.step
  refine ⟨q,m,p.tiny,hc.step,hδ,hc.family,hh,hc.basis,p.heatCandidate_permuted φ W B l n,
    p.heatCandidate_density φ W B l n,?_⟩
  exact (hs l n).full_fractions hr hb family hc.basis.normalized hh hδ p.tiny hM hc.screens

theorem paper_fraction_tensor :
    ∀ᶠ β in 𝓝[>] (0:ℝ), ∀ᶠ B in atTop, ∃ (q : Seed.Plan β) (m : Method q.setup),
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ C in atTop, ∀ θ : ℝ, 0 < θ → θ ≤ 1/5000000000 →
      ∀ᶠ M in atTop, ∀ᶠ N in atTop, Nonempty (Gauge W φ m B N) ∧
        ∀ (s : Gauge W φ m B N) (w : ℝ × Body × Body), w ∈ Gauge.Plate β J N →
          Method.MeanPath.Through (s.rolling (-w.1) w.2.1) P (-N/100) (2*R) →
          ∃ (d : Gauge.Board s w N θ M) (v : Body),
            Shooting.Decays N N θ C w.2.1.2.1 (Gauge.leading w.2.1) d.physicalReadings v := by
  filter_upwards [paper_fraction_trial φ W] with β hh
  filter_upwards [hh] with B he
  obtain ⟨q,m,_,_,_,_,_,_,_,_,h⟩ := he
  refine ⟨q,m,?_⟩
  filter_upwards [h] with R hR
  filter_upwards [hR] with J hJ
  filter_upwards [hJ] with C hC
  intro θ ht hu
  filter_upwards [hC θ ht hu] with M hM
  filter_upwards [hM] with N hN
  refine ⟨hN.1,?_⟩
  intro s w hw hy
  obtain ⟨_,d,hd⟩ := hN.2 s w hw hy
  exact ⟨d,hd.tensor⟩

#print axioms paper_fraction_tensor
end Critical.Trajectory.Chart
