import PaperAlignment.WaveCancelMixed
import PaperAlignment.WaveCancelGain

/-! Variance of the actual difference in the measured constant.
The only spatial input in addition to the native fourth moments is the
covariance decay of the cancelled local kernel. -/
noncomputable section
namespace Critical.Shield.Reset.Comparison
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open RealAxis RealAxis.HeatSymbol Trajectory.FirstContact MatrixSmoothing
open Alarm.OffBall.Source Alarm.OffBall.Source.Arc Alarm.Mass.Force
open Stay.Source.EndpointKernel Cluster ProbabilityTheory Topology
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance waveCancelVarianceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 480000
local instance waveCancelVarianceTorus : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {β N K B L : ℝ} {q : Plan β} {m : Method q.setup}
  {y : Contact (Space Ω) β} (p v : Reference y) {G₀ : KineticMatrix}
  {w d C D t : ℝ}

local notation "e₀" => torusOperatorMode 1 (0 : Grid 4)
local notation "K₀" => y.a.shortGreen y.s
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))
local notation "Pair" => UnitTorus × UnitTorus


variable {A γ θ : ℝ} {μ : Measure (Space Ω)} [IsProbabilityMeasure μ]

theorem cancel_original (hv : v.heat = y.a) (ha : y.a.ω = matrixSymbol G₀) :
    v.measureAt 1 0 = Alarm.Kernel.constant y.field := by
  have he (ω : Space Ω) : v.changed.b.V ω = y.b.V ω := by
    change y.b.V ω + (v.heat.L y.s - y.a.L y.s) = _
    rw [hv,sub_self,add_zero]
  have hf : v.changed.field = y.field := by
    funext ω
    rw [Contact.field,Contact.field,he,v.changed_G,physical_inverse v hv]
  rw [v.actual_zero ha]
  change Alarm.Kernel.constant v.changed.field = _
  rw [hf]

theorem cancel_variance (hθ : 0 ≤ θ) (hu : θ < 1) (hγ : 0 < γ) :
    ∃ U C : ℝ, 0 ≤ U ∧ 0 ≤ C ∧ ∀ {w d A D : ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
      0 ≤ d → d ≤ 1 → 0 ≤ A →
      ∀ {β : ℝ} {y : Contact (Space Ω) β} (p : Reference y) {G : KineticMatrix}
        (hG : matrixCube G (1/8)) (hs : 0 < y.S/16), y.a = matrixHeat G hG →
        (∀ i j, |G i j - p.G i j| ≤ d) → y.S = w^2 →
        Arc.Entries μ 4 hs w y.field D → Falls μ (cancelKernel p hs) w A γ →
        variance (p.measureAt 1 0 - Alarm.Kernel.constant y.field) μ ≤
          (8*(cancelCost β*d*C*D^2)^2)^θ*A^(1-θ)*U := by
  obtain ⟨U,hU,hh⟩ := cancel_gain (μ:=μ) hθ hu hγ
  obtain ⟨C,hC,hc⟩ := Arc.convolution
  refine ⟨U,C,hU,hC,?_⟩
  intro w d A D hw hw' hπ hd hd' hA β y p G hG hs ha he hS hE hf
  let v : Reference y := ⟨G,hG,G,hG,ha,fun i j => by
    rw [sub_self,abs_zero]; exact div_nonneg y.pos.le (by norm_num)⟩
  have hv : v.heat = y.a := ha.symm
  have ha' : y.a.ω = matrixSymbol G := by rw [ha]; rfl
  obtain ⟨B,hB⟩ := cancel_mixed p v hv hs hw hw' hπ hS
  have hm : Measurable (p.measureAt 1 0 - v.measureAt 1 0) := by
    have hz : p.measureAt 1 0 - v.measureAt 1 0 =
        fun ω => (cancelEntry p ω e₀ e₀).re := funext (constant_delta p v hv ha')
    rw [hz]
    exact Complex.continuous_re.measurable.comp (cancelEntry_meas p _ _)
  rw [←cancel_original v hv ha']
  exact hh hw hS hA hm hB hf (cancel_mass_change p v hv ha' hs)
    (cancel_moment p hG ha' hd hd' he hs hw hS hC (hc hw) (by decide : 0 < (2:ℕ)) hE)

end Critical.Shield.Reset.Comparison
end
