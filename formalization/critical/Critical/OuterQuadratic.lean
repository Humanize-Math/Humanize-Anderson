import Critical.OuterContraction
import Critical.OuterWick

/-! Spectral expansion of X K X 1 and identification of its expectation
on the original noise space. The deterministic bound is used twice, once
for the expectation and once for the second moment in the chaos closure. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 140000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (i : Cutoff)
  (G : KineticMatrix) (hG : matrixCube G (1/8))

def physical : Setup Ω := ⟨i,G,hG,φ.sample W i.ε⟩

local notation "a" => physical φ W i G hG
local notation "μ" => (P : Measure Ω)
local notation "e" => torusOperatorMode 1
local notation "I₀" => Setup.contraction (a) μ


def quadratic (l : Grid 4) (x : Ω) :=
  ⟪e l, (a).X x ((a).v x)⟫_ℂ

theorem product_entry (l j : Grid 4) (x : Ω) :
    ((a).coeff j : ℂ) * monomial φ W i l j x =
    ⟪(torusOperatorFourierBasis 1).repr ((a).X x (e l)) j,
      (torusOperatorFourierBasis 1).repr ((a).v x : UnitTorusL2) j⟫_ℂ := by
  rw [Setup.v,← Setup.kernelOp_eq,Setup.kernelOp_repr,HilbertBasis.repr_apply_apply,
    HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply, RCLike.inner_apply,
    inner_conj_symm,Setup.symmetry _ (φ.sample_real W i.ε) x]
  change _ = _ * ⟪e l,torusMultiplication (φ.sample W i.ε x) (e j)⟫_ℂ
  rw [ξ_entry]
  change _ * (ξ φ W i j x * _) = (_ * ξ φ W i j x) * _
  ring

theorem quadratic_series (l : Grid 4) (x : Ω) :
    HasSum (fun j => ((a).coeff j : ℂ) * monomial φ W i l j x)
      (quadratic φ W i G hG l x) := by
  let r := (torusOperatorFourierBasis 1).repr
  have he : quadratic φ W i G hG l x =
      ⟪r ((a).X x (e l)),r ((a).v x : UnitTorusL2)⟫_ℂ := by
    rw [LinearIsometryEquiv.inner_map_map,quadratic,← Setup.symmetry _ (φ.sample_real W i.ε)]
  rw [he]
  exact (lp.hasSum_inner _ _).congr_fun (fun j => product_entry φ W i G hG l j x)

private theorem finite_energy (v : UnitTorusL2) (t : Finset (Grid 4)) :
    ∑ j ∈ t, ‖(torusOperatorFourierBasis 1).repr v j‖^2 ≤ ‖v‖^2 := by
  have he : HasSum (fun k : Grid 4 => ‖(torusOperatorFourierBasis 1).repr v k‖^2)
      (‖v‖^2) := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,LinearIsometryEquiv.norm_map] using
      lp.hasSum_norm (by norm_num : (0:ℝ) < (2:ℝ≥0∞).toReal) ((torusOperatorFourierBasis 1).repr v)
  exact (he.summable.sum_le_tsum t (fun j _ => sq_nonneg _)).trans_eq he.tsum_eq


def envelope (x : Ω) :=
  (1 + ‖(a).kernelOp‖^2) * (1 + ‖φ.sample W i.ε x‖)^2

theorem envelope_integrable (n : ℕ) :
    Integrable (fun x => (envelope φ W i G hG x)^n) μ := by
  simp only [envelope,mul_pow,← pow_mul]
  exact (φ.integrable_one_add_sample_norm_pow W i.positive (2*n)).const_mul _

theorem quadratic_partial (l : Grid 4) (x : Ω) (t : Finset (Grid 4)) :
    ‖∑ j ∈ t, ((a).coeff j : ℂ) * monomial φ W i l j x‖ ≤ envelope φ W i G hG x := by
  have hx (k : Grid 4) : ‖(a).X x (e k)‖ ≤ 1 + ‖φ.sample W i.ε x‖ := by
    refine ((a).X x).le_opNorm _ |>.trans ?_
    rw [(torusOperatorMode_orthonormal 1).norm_eq_one,mul_one]
    exact (torusMultiplication_norm_le _).trans (le_add_of_nonneg_left zero_le_one)
  have hv : ‖((a).v x : UnitTorusL2)‖ ≤ ‖(a).kernelOp‖ * (1 + ‖φ.sample W i.ε x‖) := by
    rw [Setup.v,← Setup.kernelOp_eq]
    exact ((a).kernelOp.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hx 0) (norm_nonneg _))
  have hd := add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hx l) 2)
    (pow_le_pow_left₀ (norm_nonneg _) hv 2)
  rw [envelope,add_mul,one_mul,← mul_pow]
  refine (norm_sum_le _ _).trans (le_trans ?_ ((add_le_add (finite_energy _ t)
    (finite_energy _ t)).trans hd))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [product_entry]
  refine (norm_inner_le_norm _ _).trans ?_
  nlinarith [sq_nonneg (‖(torusOperatorFourierBasis 1).repr ((a).X x (e l)) j‖ -
      ‖(torusOperatorFourierBasis 1).repr ((a).v x : UnitTorusL2) j‖)]

end Critical.Trajectory.FirstContact.Outer
