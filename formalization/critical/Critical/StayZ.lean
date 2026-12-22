import Critical.StayTrace

/-! The subtracted quadratic constant is the first power of the
Green multiplier applied to the variance of the column. -/
noncomputable section
namespace Critical.Stay.Source
open PAM4D FixedMass MeasureTheory Modes
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 140000
variable {Ω : Type*} [MeasurableSpace Ω] {Q : ProbabilityMeasure Ω}
  {d : Modes.Sample Ω} {S g : ℝ} (a : Source Q d S)

theorem symmetric (x : Ω) (u v : UnitTorusL2) :
    ⟪a.W x u,v⟫_ℂ = ⟪u,a.W x v⟫_ℂ := by
  have hp (x : Ω) : ⟪potential d S x u,v⟫_ℂ = ⟪u,potential d S x v⟫_ℂ := by
    rw [potential,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
      inner_smul_left,inner_smul_right,map_neg,Complex.conj_ofReal,d.symm]
  rw [W,ContinuousLinearMap.sub_apply,ContinuousLinearMap.sub_apply,
    inner_sub_left,inner_sub_right,hp,a.M_apply,a.M_apply,
    ← integral_inner (a.integrable_apply v),← inner_conj_symm (𝕜 := ℂ) _ v,
    ← integral_inner (a.integrable_apply u),← integral_conj]
  congr 1
  exact integral_congr_ae (.of_forall fun y => (inner_conj_symm _ _).trans (hp y))

variable (hg : 0 < g) (hs : 0 < S)
include hg hs

theorem positive (j : Grid 4) : 0 < greenSymbol a.G S g j :=
  div_pos (cutoffGreenSymbol_pos (by positivity) ((matrixHeat a.G a.cube).pos j)) hs

def root (a : Source Q d S) (_hg : 0 < g) (hs : 0 < S) : UnitTorusOperator :=
  torusFourierMultiplier (fun k => (Real.sqrt (greenSymbol a.G S g k):ℂ))
    (Real.sqrt_nonneg (S/g^2 / S)) (fun k => by
      rw [Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
        (cutoffGreenSymbol_le_time ((matrixHeat a.G a.cube).pos k)) hs.le))

theorem root_repr (u : UnitTorusL2) (j : Grid 4) :
    (torusOperatorFourierBasis 1).repr (a.root hg hs u) j =
      (Real.sqrt (greenSymbol a.G S g j):ℂ) * (torusOperatorFourierBasis 1).repr u j := by
  rw [root,torusFourierMultiplier_repr]

theorem root_energy (u : UnitTorusL2) :
    ⟪u,a.kernel g u⟫_ℂ = ⟪a.root hg hs u,a.root hg hs u⟫_ℂ := by
  let e := (torusOperatorFourierBasis 1).repr
  rw [← e.inner_map_map u,← e.inner_map_map (a.root hg hs u),lp.inner_eq_tsum,lp.inner_eq_tsum]
  refine tsum_congr fun j => ?_
  change ⟪e u j,e (a.kernel g u) j⟫_ℂ =
    ⟪e (a.root hg hs u) j,e (a.root hg hs u) j⟫_ℂ
  simp only [e,a.root_repr,a.kernel_repr hg hs]
  simp only [← smul_eq_mul,inner_smul_right,inner_smul_left,Complex.conj_ofReal]
  rw [smul_smul,← Complex.ofReal_mul,Real.mul_self_sqrt (a.positive hg hs j).le]

theorem entry_norm (k : Grid 4) (x : Ω) :
    a.entry g k x = ‖a.root hg hs (a.W x (torusOperatorMode 1 k))‖^2 := by
  rw [entry,← a.symmetric,p₁,a.root_energy hg hs]
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm

theorem z_bound (k : Grid 4) {B : Grid 4 → ℝ} {D : ℝ}
    (hw : Variance Q (fun x => a.W x (torusOperatorMode 1 k)) B)
    (ha : ∀ t : Finset (Grid 4), (∑ j ∈ t, greenSymbol a.G S g j * B j) ≤ D) :
    0 ≤ a.z g k ∧ a.z g k ≤ D := by
  have hh : Second (Q : Measure Ω)
      (fun x => a.root hg hs (a.W x (torusOperatorMode 1 k))) D := by
    apply hw.multiplier _ _ (a.root_repr hg hs)
    intro t
    have hr (j : Grid 4) := Real.sq_sqrt (a.positive hg hs j).le
    simpa only [hr] using ha t
  unfold z
  simp_rw [a.entry_norm hg hs]
  exact ⟨integral_nonneg (fun _ => sq_nonneg _),hh.bound⟩

end Critical.Stay.Source
