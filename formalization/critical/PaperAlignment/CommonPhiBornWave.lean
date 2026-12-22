import Critical.BornSum
import PaperAlignment.CommonPhiOperator

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance commonPhiBornWaveFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 790000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) (k : Grid 4)
local notation "μ" => (P : Measure Ω)
open TwoLoop.Return

local notation "I" => Grid 4
variable {Q : KineticMatrix} {τ N K a c : ℝ} {p : TwoLoop.Endpoint}
open Shield.Alarm ProbabilityTheory Born
variable {δ C : ℝ} (y : Contact Ω δ)
attribute [local instance] Critical.fourier_separable
open Shield.Prescribed

theorem operator_second {X : Ω → UnitTorusL2} (hx : Measurable X)
    (he : Stay.Second μ X C) {T : UnitTorusOperator} (ht : ‖T‖ ≤ 1) :
    Stay.Second μ (fun z => T (X z)) C := by
  have hh (z) : ‖T (X z)‖^2 ≤ ‖X z‖^2 := pow_le_pow_left₀ (norm_nonneg _)
    ((T.le_of_opNorm_le ht (X z)).trans_eq (one_mul _)) 2
  have hi : Integrable (fun z => ‖T (X z)‖^2) μ := he.integrable.mono'
    (((T.continuous.measurable.comp hx).norm.pow_const 2).aestronglyMeasurable)
    (.of_forall fun z => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hh z)
  exact ⟨hi,(integral_mono hi he.integrable hh).trans he.bound⟩

variable {R : KineticMatrix} {t : ℝ} (hR : matrixCube R (1/8)) (ht : 0 < t) (hn : 0 < N)
local notation "F₀" => Phi.operator hR ht hn

theorem phi_mode (l : Grid 4) :
    F₀ (torusOperatorMode 1 l) = Phi.coefficient hR ht hn l • torusOperatorMode 1 l := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext j
  rw [Phi.operator,torusFourierMultiplier_repr,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  by_cases hj : j = l
  · rw [hj]
  rw [HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply,
    (torusOperatorMode_orthonormal 1).inner_eq_zero hj,mul_zero,mul_zero]

theorem phi_response {D : UnitTorus → Ω → ℝ} {T : Ω → UnitTorusOperator}
    (g : ℝ) (h : matrixCube Q (1/8)) (hs : 0 < τ)
    (hi : i.ε * φ.radius < 1 / 2) (hd : Density.Small P D a) (hu : Density.Bounds D T) :
    Stay.Second μ (fun z => T z (F₀ (wave φ W i h τ g z)))
      (3*a*(energyPrice φ*amplitudeSq i τ g)) := by
  refine hd.response (W := W) hu ?_ ?_ (operator_second (wave_measure φ W i h τ g)
    (wave_energy φ W i h hs hi g).1 (Phi.contract hR ht hn))
  · intro j
    simp_rw [Phi.operator,torusFourierMultiplier_repr,wave_repr φ W i j h hs]
    exact (((mode_test φ W i j).mul _).mul _).mul _
  intro j
  simp_rw [Phi.operator,torusFourierMultiplier_repr,wave_repr φ W i j h hs]
  exact measurable_const.mul (measurable_const.mul (measurable_const.mul (ξ_measurable φ W i j)))

end Critical.Trajectory.FirstContact.Outer
