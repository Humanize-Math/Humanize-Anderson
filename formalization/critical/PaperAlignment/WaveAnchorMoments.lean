import PaperAlignment.WaveAnchorMultiplier
import PaperAlignment.WaveAnchorFree

/-! An integrated estimate for the mean-square error after subtracting
the zero-potential change. Only the original smoothed second moments
enter the right-hand side. -/
noncomputable section
namespace Critical.Shield.Reset.Comparison
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open RealAxis RealAxis.HeatSymbol Trajectory.FirstContact MatrixSmoothing
open Alarm.OffBall.Source Alarm.OffBall.Source.Arc Alarm.Mass.Force
open Stay.Source.EndpointKernel Cluster ProbabilityTheory Topology
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance waveAnchorMomentsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 480000
local instance waveAnchorMomentsVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {β N K B L : ℝ} {q : Plan β} {m : Method q.setup}
  {y : Contact (Space Ω) β} (p v : Reference y) {G₀ : KineticMatrix}
  {w d C D t : ℝ}

local notation "e₀" => torusOperatorMode 1 (0 : Grid 4)
local notation "K₀" => y.a.shortGreen y.s
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))
local notation "Pair" => UnitTorus × UnitTorus

variable (hb : β ≤ 1)

def residual (z : Space Ω) (u : Pair) :=
  spread p v z u - spread (vacantRef p hb) (vacantRef v hb) z u

theorem residual_mixed (hs : y.S ≤ 1) (hd : ∀ i j, |p.G i j - v.G i j| ≤ d^4) :
    Force.Mixed (residual p v hb) (2*(512*(heatConstant 1/β)^2*d^4)) := by
  have hh := spread_mixed p v hs (ε:=d^4) (by positivity) hd
  have hh' := spread_mixed (vacantRef p hb) (vacantRef v hb) hs (ε:=d^4) (by positivity) hd
  rw [two_mul]
  exact ⟨hh.meas.sub hh'.meas,add_nonneg hh.nonneg hh'.nonneg,
    fun z u => (norm_sub_le _ _).trans (add_le_add (hh.bound z u) (hh'.bound z u))⟩

def residuePrice (β d : ℝ) :=
  3*(2*((4*markCost β)*d^3)^2+((4*markCost β)*d^3)^4)

theorem residual_square (hv : v.heat = y.a) (hG : matrixCube G₀ (1/8))
    (ha : y.a.ω = matrixSymbol G₀) (he : 0 ≤ d)
    (hd : ∀ i j, |G₀ i j - p.G i j| ≤ d^4) (hs : y.S ≤ 1)
    (ht : 0 < y.S/16) (z : Space Ω) :
    (∫ u, ‖residual p v hb z u‖^2 ∂ρ) ≤
      y.S^6*residuePrice β d*squareHeat ht (y.field z) := by
  have hh (u : Pair) : ‖residual p v hb z u‖^2 =
      y.S^6*‖trialKernel (marked p z) (plain y) (y.field z) u +
        trialKernel (plain y) (marked (vacantRef p hb) z) (y.field z) u +
        trialKernel (marked p z) (marked (vacantRef p hb) z) (y.field z) u‖^2 := by
    rw [residual,vacant_formula p v hb hv,norm_mul,Complex.norm_real,Real.norm_of_nonneg
      (pow_nonneg y.positive.le _),mul_pow,←pow_mul]
  simp_rw [hh]
  rw [integral_const_mul,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg y.positive.le _)
  exact three_bound (anchor_mark p z hG ha he hd hs ht) (plain_bound y hG ha ht)
    (anchor_mark (vacantRef p hb) z hG ha he hd hs ht) (y.field z)

theorem residual_average (hv : v.heat = y.a) (hG : matrixCube G₀ (1/8))
    (ha : y.a.ω = matrixSymbol G₀) (he : 0 ≤ d)
    (hd : ∀ i j, |G₀ i j - p.G i j| ≤ d^4) (hv' : v.G = G₀) (hs : y.S ≤ 1)
    (ht : 0 < y.S/16) (P : ProbabilityMeasure Ω) (hw : 0 < w) (hc : Arc.Convolution w C)
    (hm : Arc.Entries (supply P) 2 ht w y.field D) :
    (∫ u, secondCost (supply P) (residual p v hb) u ∂ρ) ≤
      y.S^6*residuePrice β d*(C*w^4*(D/w^6)^2) := by
  have hh := residual_mixed p v hb (d:=d) hs
    (fun i j => by rw [hv',abs_sub_comm]; exact hd i j)
  have hi := mixed_square (μ := supply P) hh
  obtain ⟨ha',hb'⟩ := weighted_square hw hc y.field_meas hm
  rw [(mixed_integral hh).2]
  refine (integral_mono hi.integral_prod_left (ha'.const_mul _)
    (fun z => residual_square p v hb hv hG ha he hd hs ht z)).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hb' (by unfold residuePrice; positivity)

end Critical.Shield.Reset.Comparison
end
