import Critical.TangentStartVector

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Start
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovStartFieldFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovStartFieldTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}

open TwoLoop.Return
local notation "I" => PAM4D.Grid 4


variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff)
  {v a b d t p c γ : ℝ}

open Ward Shield.RollingNoise.Six
open scoped NNReal ENNReal
local notation "ν" => (volume : Measure UnitTorus)


def sampleCost := 32*((2 * φ.radius)^2 * φ.bound)
theorem sampleCost_nn : 0 ≤ sampleCost φ := by
  have hb : 0 ≤ φ.bound := (abs_nonneg _).trans (φ.bounded 0)
  unfold sampleCost
  positivity

theorem point_moment (hcell : i.ε * φ.radius < 1 / 2) (y : UnitTorus) :
    eLpNorm (fun z => φ.sample W i.ε z y) 512 μ ≤
      ENNReal.ofReal (sampleCost φ / i.ε^2) := by
  let a := microscopicNoiseTest i.positive φ.radius_nonneg
    φ.smooth.continuous.measurable φ.support φ.bounded y
  let hmeas := realMollifierDilation4_measurable i.ε φ.smooth.continuous.measurable
  let hsupp := realMollifierDilation4_support i.positive φ.support
  let hbnd := realMollifierDilation4_abs_bound i.positive φ.bounded
  let u := euclideanMollifierNoiseTest hmeas hsupp hbnd 0
  have hr := mul_nonneg i.positive.le φ.radius_nonneg
  have he : ‖a‖ = ‖u‖ :=
    periodicMollifierNoiseTest_norm_eq le_rfl hr hmeas hsupp hbnd hcell y
  have hh : eLpNorm (fun z => φ.sample W i.ε z y) 512 μ ≤ eLpNorm (W.evaluate a) 512 μ := by
    apply eLpNorm_mono_ae
    filter_upwards [φ.sample_ae W i.positive y] with z hz
    rw [hz,Complex.norm_real]
  have hi := whiteNoise_terminal_eLpNorm_nat_le W a 512
  norm_num at hi
  refine hh.trans (hi.trans (ENNReal.ofReal_le_ofReal ?_))
  rw [he,show Real.sqrt 1024 = 32 from (Real.sqrt_eq_iff_mul_self_eq (by norm_num)
    (by norm_num)).mpr (by norm_num)]
  have hb : 0 ≤ φ.bound := (abs_nonneg _).trans (φ.bounded 0)
  have hp := i.positive
  refine (mul_le_mul_of_nonneg_left (euclideanMollifierNoiseTest_norm_le hmeas hr
    (div_nonneg hb (pow_nonneg hp.le 4)) hsupp hbnd 0) (by norm_num : (0:ℝ) ≤ 32)).trans_eq ?_
  unfold sampleCost
  field_simp
  ring

theorem field_moment (hcell : i.ε * φ.radius < 1/2) (hg : 0 < γ) (f : H) :
    eLpNorm (fun z => freeNoise φ W i γ z f) 512 μ ≤
      ENNReal.ofReal (sampleCost φ * γ / i.ε^2 * ‖f‖) := by
  have hp := i.positive
  have hn := sampleCost_nn φ
  have he := vector_moment (φ.sample W i.ε) (φ.measurable_sample W i.ε)
    (show 0 < 256 by decide) (by positivity : 0 ≤ sampleCost φ / i.ε^2)
    (by norm_num;exact point_moment φ W i hcell) f
  norm_num at he
  change eLpNorm ((γ:ℂ) • fun z => torusMultiplication (φ.sample W i.ε z) f) 512 μ ≤ _
  rw [eLpNorm_const_smul,← ofReal_norm_eq_enorm,Complex.norm_real,Real.norm_of_nonneg hg.le]
  refine (mul_le_mul_of_nonneg_left he (zero_le _)).trans_eq ?_
  rw [← ENNReal.ofReal_mul hg.le]
  congr 1
  ring

end Critical.Trajectory.FirstContact.Outer.Start
