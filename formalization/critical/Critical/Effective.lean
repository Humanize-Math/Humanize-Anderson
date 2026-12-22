import Critical.BandRun

/-! A screened inverse determines the effective potential, the two heat
multipliers and the entire family of damped effective inverses. -/
noncomputable section
namespace Critical.RealAxis.HeatSymbol
open PAM4D FixedMass Readout MeasureTheory
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

private theorem sym {T : Op} {a : Grid 4 → ℝ}
    (ht : ∀ u k, (torusOperatorFourierBasis 1).repr (T u) k =
      (a k : ℂ) * (torusOperatorFourierBasis 1).repr u k)
    (u v : UnitTorusL2) : ⟪T u,v⟫_ℂ = ⟪u,T v⟫_ℂ := by
  let e := (torusOperatorFourierBasis 1).repr
  rw [← e.inner_map_map (T u),← e.inner_map_map u,lp.inner_eq_tsum,lp.inner_eq_tsum]
  refine tsum_congr fun k => ?_
  change ⟪e (T u) k,e v k⟫_ℂ = ⟪e u k,e (T v) k⟫_ℂ
  simp only [e,ht,← smul_eq_mul,inner_smul_right,inner_smul_left,Complex.conj_ofReal]

private theorem mode {T : Op} {a : Grid 4 → ℝ}
    (ht : ∀ u k, (torusOperatorFourierBasis 1).repr (T u) k =
      (a k : ℂ) * (torusOperatorFourierBasis 1).repr u k)
    (k : Grid 4) :
    T (torusOperatorMode 1 k) = (a k : ℂ) • torusOperatorMode 1 k := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext l
  rw [ht,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  by_cases hl : l = k
  · rw [hl]
  · rw [HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply,
      (torusOperatorMode_orthonormal 1).inner_eq_zero hl,mul_zero,mul_zero]

variable (a : HeatSymbol) (s : ℝ)
def shortGreen : Op :=
  torusFourierMultiplier (fun k => (cutoffGreenSymbol (time s) (a.ω k) : ℂ))
    (time_pos s).le (fun k => by
      rw [Complex.norm_real,Real.norm_of_nonneg (cutoffGreenSymbol_pos (time_pos _) (a.pos _)).le]
      exact cutoffGreenSymbol_le_time (a.pos _))

def halfHeat : Op :=
  torusFourierMultiplier (fun k => (freeHeatSymbol (time s/2) (a.ω k) : ℂ))
    zero_le_one (fun k => by
      rw [Complex.norm_real,Real.norm_of_nonneg (freeHeatSymbol_pos _ _).le]
      exact freeHeatSymbol_le_one (half_pos (time_pos _)).le (a.pos _).le)

theorem shortGreen_mode (k : Grid 4) :
    a.shortGreen s (torusOperatorMode 1 k) =
      (cutoffGreenSymbol (time s) (a.ω k) : ℂ) • torusOperatorMode 1 k :=
  mode (a := fun j => cutoffGreenSymbol (time s) (a.ω j))
    (by intros; rw [shortGreen,torusFourierMultiplier_repr]) k

theorem halfHeat_mode (k : Grid 4) :
    a.halfHeat s (torusOperatorMode 1 k) =
      (freeHeatSymbol (time s/2) (a.ω k) : ℂ) • torusOperatorMode 1 k :=
  mode (a := fun j => freeHeatSymbol (time s/2) (a.ω j))
    (by intros; rw [halfHeat,torusFourierMultiplier_repr]) k

theorem sym_L (u v : UnitTorusL2) :
    ⟪a.L s u,v⟫_ℂ = ⟪u,a.L s v⟫_ℂ :=
  sym (a := fun j => correctionSymbol (time s) (a.ω j))
    (by intros; rw [L,torusFourierMultiplier_repr]) u v

theorem sym_F (u v : UnitTorusL2) :
    ⟪a.F s u,v⟫_ℂ = ⟪u,a.F s v⟫_ℂ :=
  sym (a := a.bridge s) (by intros; rw [F,torusFourierMultiplier_repr]) u v

theorem sym_short (u v : UnitTorusL2) :
    ⟪a.shortGreen s u,v⟫_ℂ = ⟪u,a.shortGreen s v⟫_ℂ :=
  sym (a := fun j => cutoffGreenSymbol (time s) (a.ω j))
    (by intros; rw [shortGreen,torusFourierMultiplier_repr]) u v

variable {Ω : Type*} [MeasurableSpace Ω] (d : Modes.Sample Ω)
  (R : Ω → Op) (hR : Measurable R)
  (hi : ∀ ω, IsDomainInverse (a.screened s (d.A ω)) (R ω))

include hi in
theorem sym_screen (ω : Ω) (u v : UnitTorusL2) :
    ⟪R ω u,v⟫_ℂ = ⟪u,R ω v⟫_ℂ := by
  let x (w : UnitTorusL2) : UnitTorusDomain := ⟨R ω w,(hi ω).inDomain w⟩
  have he (w) : d.A ω (x w) + a.L s (R ω w) = w := (hi ω).apply_inverse _
  have hx := d.symmetric ω (x u) (x v)
  change ⟪d.A ω (x u),R ω v⟫_ℂ = ⟪R ω u,d.A ω (x v)⟫_ℂ at hx
  calc
    _ = ⟪R ω u,d.A ω (x v) + a.L s (R ω v)⟫_ℂ := by rw [he]
    _ = ⟪d.A ω (x u) + a.L s (R ω u),R ω v⟫_ℂ := by
      rw [inner_add_right,inner_add_left,hx,a.sym_L]
    _ = _ := by rw [he]

include hR hi in
def effective (ref : Modes.Kinetic) : Modes.Sample Ω where
  ref := ref
  V ω := -(a.F s * (R ω - a.shortGreen s) * a.F s)
  meas u := by
    have hc : Continuous (fun X : Op => (-(a.F s * (X - a.shortGreen s) * a.F s)) u) :=
      (continuous_const.mul (continuous_id.sub continuous_const) |>.mul
        continuous_const).neg.clm_apply continuous_const
    exact hc.measurable.comp hR
  symm ω u v := by
    change ⟪-(a.F s ((R ω - a.shortGreen s) (a.F s u))),v⟫_ℂ =
      ⟪u,-(a.F s ((R ω - a.shortGreen s) (a.F s v)))⟫_ℂ
    rw [inner_neg_left,inner_neg_right,a.sym_F,← a.sym_F s u,
      ContinuousLinearMap.sub_apply,ContinuousLinearMap.sub_apply,
      inner_sub_left,inner_sub_right,a.sym_screen s d R hi,a.sym_short]

end Critical.RealAxis.HeatSymbol
