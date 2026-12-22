import Critical.OuterEnergy

/-! The outer counterterm uses the exact expectation of the same
short Green multiplier as the trial vector. The bound is uniform
over the kinetic matrices in the recorded cube. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Setup
open PAM4D FixedMass MeasureTheory Modes Stay
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 140000
variable {Ω : Type*} (a : Setup Ω)

def input (x : Ω) : UnitTorusL2 := a.X x oneMode

theorem symmetry (hr : ∀ x z, (a.field x z).im = 0) (x : Ω) (u v : UnitTorusL2) :
    ⟪a.X x u,v⟫_ℂ = ⟪u,a.X x v⟫_ℂ := by
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [torusMultiplication_coe (a.field x) u,torusMultiplication_coe (a.field x) v]
    with z hu hv
  rw [X,hu,hv,RCLike.inner_apply,RCLike.inner_apply,map_mul,
    Complex.conj_eq_iff_im.mpr (hr x z)]
  ring

def root : UnitTorusOperator :=
  torusFourierMultiplier (fun k => (Real.sqrt (a.coeff k):ℂ))
    (Real.sqrt_nonneg (a.i.ε^2*a.i.length)) (fun k => by
      rw [Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt (a.coeff_le_time k))

theorem root_repr (u : UnitTorusL2) (j : Grid 4) :
    (torusOperatorFourierBasis 1).repr (a.root u) j =
      (Real.sqrt (a.coeff j):ℂ) * (torusOperatorFourierBasis 1).repr u j := by
  rw [root,torusFourierMultiplier_repr]

theorem root_energy (u : UnitTorusL2) :
    ⟪u,a.kernelOp u⟫_ℂ = ⟪a.root u,a.root u⟫_ℂ := by
  let e := (torusOperatorFourierBasis 1).repr
  rw [← e.inner_map_map u,← e.inner_map_map (a.root u),lp.inner_eq_tsum,lp.inner_eq_tsum]
  refine tsum_congr fun j => ?_
  change ⟪e u j,e (a.kernelOp u) j⟫_ℂ = ⟪e (a.root u) j,e (a.root u) j⟫_ℂ
  simp only [e,a.root_repr,a.kernelOp_repr]
  simp only [← smul_eq_mul,inner_smul_right,inner_smul_left,Complex.conj_ofReal]
  rw [smul_smul,← Complex.ofReal_mul,Real.mul_self_sqrt (a.coeff_nonneg j)]

theorem contraction_integrand (hr : ∀ x z, (a.field x z).im = 0) (x : Ω) :
    ⟪oneMode,a.X x (a.v x)⟫_ℂ = (‖a.root (a.input x)‖^2:ℝ) := by
  rw [← a.symmetry hr,input,v,← a.kernelOp_eq,a.root_energy,inner_self_eq_norm_sq_to_K,
    Complex.ofReal_pow]
  rfl

theorem contraction_estimate [MeasurableSpace Ω] {Q : ProbabilityMeasure Ω}
    {A B : ℝ} (hr : ∀ x z, (a.field x z).im = 0)
    (h : Energy Q a.input a.i.ε A B) (hL : 1 ≤ a.i.length) :
    Integrable (fun x => (⟪oneMode,a.X x (a.v x)⟫_ℂ).re) (Q : Measure Ω) ∧
    0 ≤ a.contraction (Q : Measure Ω) ∧
    |a.contraction (Q : Measure Ω)| ≤ (A+B*sumCost)/a.i.ε^2 := by
  have hp : Variance Q a.input (power Q a.input) := ⟨h.modes.integrable,fun _ => le_rfl⟩
  have hs : Second (Q : Measure Ω) (fun x => a.root (a.input x))
      ((A+B*sumCost)/a.i.ε^2) := by
    refine hp.multiplier _ _ a.root_repr ?_
    intro t
    have hr' (j : Grid 4) := Real.sq_sqrt (a.coeff_nonneg j)
    simpa only [hr'] using h.first hL t
  unfold contraction
  simp_rw [a.contraction_integrand hr,Complex.ofReal_re]
  have hn : 0 ≤ ∫ x, ‖a.root (a.input x)‖^2 ∂(Q : Measure Ω) :=
    integral_nonneg (fun _ => sq_nonneg _)
  rw [abs_of_nonneg hn]
  exact ⟨hs.integrable,hn,hs.bound⟩

end Critical.Trajectory.FirstContact.Outer.Setup
