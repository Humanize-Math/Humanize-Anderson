import PaperAlignment.TwinMomentPrice
import PaperAlignment.TwinMomentScalar
import PaperAlignment.TwinMomentIntegrable

/-! Uniform sixth moment bound for the unbounded observation used
in the independent-copy test. The hypotheses on sections and references
are the same as for the wave estimates, with fixed variance budget A₀. -/
noncomputable section
namespace Critical.Shield.Reset.Comparison
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open RealAxis RealAxis.HeatSymbol Trajectory.FirstContact
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} {q : Plan β} (m : Method q.setup)

open Stay.Source.EndpointKernel Cluster MatrixSmoothing
variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem record_six (L B : ℝ) (hm : MovingProbes m) (hprof : m.Profiles) (A₀ : ℝ) :
    ∀ᶠ k in atTop,
    ∀ (p : Record.Point (scale k) L) (r : Mesh q.setup (scale k) (micro (L+1) B p.i))
    (h : Start φ (Seed.copy W 0) q.setup (L+1) B (scale k) p.i)
    (ht : Fits q.setup (scale k) ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
    (hd : β ≤ 10*q.δ) (u : SectionAt r), u.s = (2*β)*scale k →
    let y := recordContact W φ m p r h ht hp hd u
    ∀ v : Reference y,
    v.fixedVariance (Shield.law P) ≤ A₀/scale k →
    MemLp (v.measureAt 1 0) 2 (supply P) ∧
    Integrable (fun ω => |v.measureAt 1 0 ω - ∫ x, v.measureAt 1 0 x ∂supply P|^6) (supply P) ∧
    (∫ ω, |v.measureAt 1 0 ω - ∫ x, v.measureAt 1 0 x ∂supply P|^6 ∂supply P) ≤
      (scale k)^(-(5/2):ℝ) := by
  have hσ : 0 < (1/4:ℝ) := by norm_num
  have hσ' : 0 < 4*(1/4:ℝ) := by norm_num
  have hu' : 4*(1/4:ℝ) ≤ 1 := by norm_num
  obtain ⟨A,C,c,hA,hC,hc,H⟩ := shifted_locality W φ q m (L:=L) (B:=B) hσ' hu' hprof
  filter_upwards [scale_tendsto.eventually H,
    twin_price_scale (Q:=Shield.law P) hc hC.le (zero_lt_one.trans_le hA) q.beta,
    Twin.sixth_cost (μ:=supply P) A₀] with k hn hcost hsix
  intro p r h ht hp hh u hu y v hv
  let z := recordWidth W φ m p r h ht hp hh u v hσ le_rfl
  let j := u.k-1
  let T := m.data W φ p.i r j
  let d := m.tapeContact W φ q p r h ht hp hh u j
  let a := match_anchor v d rfl
  have hy : paperHeatEntry v.changed hσ' hu' = revised a hσ' hu' ∘ T := by
    funext ω l
    refine match_revised hσ' hu' (v:=d) v rfl rfl ?_ l
    exact (data_potential W φ q m p r h ht hp hh u ω 0).symm
  obtain ⟨hpad,hk⟩ := hn p r h ht hp hh u
  have hs : SpatialSplit (supply P) T (A*Real.sqrt y.S) :=
    split_supply W φ m p.i r (prior_index W φ q p r h u) hpad
  have hw : 0 < Real.sqrt y.S := Real.sqrt_pos.mpr y.positive
  have he : (Real.sqrt y.S)^2 = time (2*β*scale k) := by
    rw [Real.sq_sqrt y.positive.le]
    exact congrArg time hu
  have hvv := recorded_stationary W φ m p r h ht hp hh u v hm
  have hr := recorded_real W φ m p r h ht hp hh u v
  have hz := hcost hw he (hk a) (m.data_measurable W φ p.i r j) hs
    (physical_center hσ' hu' z rfl rfl hy) (z.field hvv) (z.zero_read hr (Shield.law P))
  obtain ⟨hi,hj⟩ := v.twin_integrable (Shield.law P)
  refine ⟨hi,hj,hsix (v.measure_integrable (Shield.law P) 0) hv ?_⟩
  rw [v.actual_zero (G₁:=p.G) rfl]
  exact hz

end Critical.Shield.Reset.Comparison
end
