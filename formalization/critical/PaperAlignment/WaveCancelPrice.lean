import PaperAlignment.WaveCancelPerturb
import PaperAlignment.WaveCancelRate

/-! The two readings are taken on the same samples. Their difference
has variance at most M N^{-7/2}, so the difference of the variances
is at most (J+2M) N^{-9/4} given native variance J/N. -/
noncomputable section
namespace Critical.Shield.Reset.Comparison
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open RealAxis RealAxis.HeatSymbol Trajectory.FirstContact MatrixSmoothing
open Alarm.OffBall.Source Alarm.OffBall.Source.Arc Alarm.Mass.Force
open Stay.Source.EndpointKernel Cluster ProbabilityTheory Topology
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance waveCancelPriceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 480000
local instance waveCancelPriceTorus : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {β N K B L : ℝ} {q : Plan β} {m : Method q.setup}
  {y : Contact (Space Ω) β} (p v : Reference y) {G₀ : KineticMatrix}
  {w d C D t : ℝ}

local notation "e₀" => torusOperatorMode 1 (0 : Grid 4)
local notation "K₀" => y.a.shortGreen y.s
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))
local notation "Pair" => UnitTorus × UnitTorus


variable {M J : ℝ} {μ : Measure (Space Ω)} [IsProbabilityMeasure μ]

theorem cancel_compare (_hm : 0 ≤ M) (hn : 1 ≤ N) {X Y : Space Ω → ℝ}
    (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ) (hb : variance Y μ ≤ J/N)
    (hd : variance (X-Y) μ ≤ M*N^(-(7/2:ℝ))) :
    |variance X μ - variance Y μ| ≤ (J+2*M)*N^(-(1/4:ℝ))/N^2 := by
  have hp := zero_lt_one.trans_le hn
  have ht : 0 < N^(-(5/4:ℝ)) := by positivity
  have hr : 1+1/N^(-(5/4:ℝ)) ≤ 2*N^(5/4:ℝ) := by
    rw [Real.rpow_neg hp.le,one_div,inv_inv,two_mul]
    exact add_le_add (Real.one_le_rpow hn (by norm_num)) le_rfl
  refine (cancel_perturb hx hy ht).trans ((add_le_add (mul_le_mul_of_nonneg_left hb ht.le)
    (mul_le_mul hr hd (variance_nonneg _ _) (by positivity))).trans_eq ?_)
  rw [show N^(-(5/4:ℝ))*(J/N)=J*(N^(-(5/4:ℝ))*N^(-1:ℝ)) by
      rw [Real.rpow_neg_one]; ring,
    show 2*N^(5/4:ℝ)*(M*N^(-(7/2:ℝ)))=2*M*(N^(5/4:ℝ)*N^(-(7/2:ℝ))) by ring,
    ←Real.rpow_add hp,←Real.rpow_add hp,show -(5/4:ℝ)+ -1 = -(9/4:ℝ) by norm_num,
    show (5/4:ℝ) + -(7/2:ℝ) = -(9/4:ℝ) by norm_num,← add_mul,
    show -(9/4:ℝ)= -(1/4:ℝ) + (-1) + (-1) by norm_num,Real.rpow_add hp,
    Real.rpow_add hp,Real.rpow_neg_one]
  ring

theorem cancel_readings (hG : matrixCube G₀ (1/8)) (ha : y.a = matrixHeat G₀ hG)
    (hm : 0 ≤ M) (hn : 1 ≤ N) (hb : variance (Alarm.Kernel.constant y.field) μ ≤ J/N)
    (hd : variance (p.measureAt 1 0-Alarm.Kernel.constant y.field) μ ≤ M*N^(-(7/2:ℝ))) :
    |variance (p.measureAt 1 0) μ - variance (Alarm.Kernel.constant y.field) μ| ≤
      (J+2*M)*N^(-(1/4:ℝ))/N^2 := by
  let v : Reference y := ⟨G₀,hG,G₀,hG,ha,fun i j => by
    rw [sub_self,abs_zero]; exact div_nonneg y.pos.le (by norm_num)⟩
  have hv : v.heat = y.a := ha.symm
  have ha' : y.a.ω = matrixSymbol G₀ := by rw [ha]; rfl
  have hy := cancel_lp v ha' μ
  rw [cancel_original v hv ha'] at hy
  exact cancel_compare hm hn (cancel_lp p ha' μ) hy hb hd

end Critical.Shield.Reset.Comparison
end
