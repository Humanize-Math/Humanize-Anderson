import PaperAlignment.WaveAnchorCosine
import PaperAlignment.WaveAnchorVacantMode

/-! The mean of a single normalized native entry is small on the same
scale as the prescribed heat moments. This estimate is needed even
at nonzero fixed frequencies when undoing the incident width. -/
noncomputable section
namespace Critical.Shield.Reset.Comparison
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open RealAxis RealAxis.HeatSymbol Trajectory.FirstContact MatrixSmoothing
open Alarm.OffBall.Source Alarm.OffBall.Source.Arc Alarm.Mass.Force
open Stay.Source.EndpointKernel Cluster ProbabilityTheory Topology
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance waveAnchorNativeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 480000
local instance waveAnchorNativeVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {β N K B L : ℝ} {q : Plan β} {m : Method q.setup}
  {y : Contact (Space Ω) β} (p v : Reference y) {G₀ : KineticMatrix}
  {w d C D t : ℝ}

local notation "e₀" => torusOperatorMode 1 (0 : Grid 4)
local notation "K₀" => y.a.shortGreen y.s
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))
local notation "Pair" => UnitTorus × UnitTorus

variable {γ A T E : ℝ}

theorem native_square (hv : v.heat = y.a) (hG : matrixCube G₀ (1/8))
    (ha : y.a.ω = matrixSymbol G₀) (ht : 0 < y.S/16) (P : ProbabilityMeasure Ω)
    (hw : 0 < w) (hc : Arc.Convolution w C)
    (hm : Arc.Entries (supply P) 2 ht w y.field D)
    (hf : Force.Mixed (paperHeatEntry v.changed zero_lt_one le_rfl) B) :
    (∫ u, secondCost (supply P) (paperHeatEntry v.changed zero_lt_one le_rfl) u ∂ρ) ≤
      y.S^6*(C*w^4*(D/w^6)^2) := by
  have hi := mixed_square (μ := supply P) hf
  obtain ⟨ha',hb'⟩ := weighted_square hw hc y.field_meas hm
  have he (z : Space Ω) (u : Pair) : ‖paperHeatEntry v.changed zero_lt_one le_rfl z u‖^2 =
      y.S^6*‖trialKernel (plain y) (plain y) (y.field z) u‖^2 := by
    rw [paperHeatEntry,legEntry,smoothEntry,marker_native v hv,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (pow_nonneg v.changed.positive.le _),mul_pow,←pow_mul]
    rfl
  have h₀ (z : Space Ω) : (∫ u, ‖paperHeatEntry v.changed zero_lt_one le_rfl z u‖^2 ∂ρ) ≤
      y.S^6*squareHeat ht (y.field z) := by
    simp_rw [he]
    rw [integral_const_mul]
    have hb := plain_bound y hG ha ht
    exact mul_le_mul_of_nonneg_left (by simpa using trial_pair hb hb (y.field z))
      (pow_nonneg y.positive.le _)
  rw [(mixed_integral hf).2]
  refine (integral_mono hi.integral_prod_left (ha'.const_mul _) h₀).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hb' (pow_nonneg y.positive.le _)

theorem incident_wave (P : ProbabilityMeasure Ω) (ha : y.a.ω = matrixSymbol G₀)
    (h : Bounded p.changed zero_lt_one le_rfl C) (k : Grid 4) :
    let F := fun u => (y.S:ℂ)*wave k u
    Integrable (fun u => F u * heatMean P p u) ρ ∧
      (∫ u, F u * heatMean P p u ∂ρ).re =
        y.S^3*damp G₀ 1 y.S k*(y.S*diagonalMean P p.changed k) := by
  have hi := h.integrable P (wave_continuous k) (fun u => by rw [wave_norm];norm_num)
  have he : (∫ u, wave k u * heatMean P p u ∂ρ).re =
      y.S^3*damp G₀ 1 y.S k*diagonalMean P p.changed k := by
    simp_rw [heatMean,sampleMean,←integral_const_mul]
    rw [←integral_integral_swap hi]
    simp_rw [Comparison.diagonal]
    have h₀ : (∫ z, torusOperatorKernelCoeff (p.changed.field z) k k ∂supply P).re =
        diagonalMean P p.changed k := (integral_re (h.diagonal P k)).symm
    rw [integral_const_mul,←Complex.ofReal_mul,Complex.re_ofReal_mul,h₀,
      show p.changed.a.ω = matrixSymbol G₀ from ha]
    rfl
  have hj : Integrable (fun u => wave k u*heatMean P p u) ρ := by
    simp_rw [heatMean,sampleMean,←integral_const_mul]
    exact hi.integral_prod_right
  dsimp only
  simp only [mul_assoc (y.S:ℂ)]
  refine ⟨hj.const_mul _,?_⟩
  rw [integral_const_mul,Complex.re_ofReal_mul,he]
  ring

theorem native_incident_bound (P : ProbabilityMeasure Ω) (hG : matrixCube G₀ (1/8))
    (ha : y.a.ω = matrixSymbol G₀) (hC : 0 ≤ C) (h : AllShort y w C γ)
    (hw : 0 < w) (ht : y.S = w^2) (hs : y.S ≤ 1) (hT : 0 < T) (hD : 0 < D)
    (hc : Collar γ A)
    (hm : (∫ u, secondCost (supply P) (paperHeatEntry v.changed zero_lt_one le_rfl) u ∂ρ) ≤
      w^4*D^2) (k : Grid 4) :
    |y.S * diagonalMean P v.changed k| ≤
      Real.exp (4*frequency k)*collarPrice C γ A T D := by
  obtain ⟨hi,he⟩ := incident_wave v P ha (h v).bounded k
  have hf := (h v).bounded.mixed hC
  have hF (u : Pair) : ‖(y.S:ℂ)*wave k u‖ ≤ 1 * (w^2 + dist u.1 u.2^2) := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg y.positive.le,wave_norm,ht,mul_one,one_mul]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have h₀ := hc hw hT hD hC zero_le_one
    (F:=fun u => (y.S:ℂ)*wave k u) (H:=heatMean P v) hi (mixed_integral hf).1
    (fun u => norm_average_sq (hf.section₁ u).integrable (mixed_two hf u)) hm
    ((h v).mean P hw) hF
  rw [he] at h₀
  exact exp_undo hG hs k (h₀.trans_eq (by rw [ht]; ring))

end Critical.Shield.Reset.Comparison
end
