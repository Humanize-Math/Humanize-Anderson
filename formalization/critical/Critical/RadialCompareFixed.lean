import Critical.RadialCompareSymbol
import Critical.ContactQuarterMedium

/-! The fixed-reference readout uses the same physical operator as
the moving readout. Only the screening correction is changed. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis RealAxis.HeatSymbol Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {δ ε t x u g L : ℝ} {G₀ : KineticMatrix}
  (y : Contact Ω δ)


def fixedOp (z : Ω) := Screen.iso.screened y.s (y.b.A z)

theorem corr_eq (a : HeatSymbol) : Screen.corr a y.S = a.L y.s := by
  rw [S,time,Screen.corr_radius a (Real.exp_pos _),Real.log_exp,neg_neg]

theorem fixed_solve (h : Screen.Near y.a δ) (hd : δ ≤ 1) (z : Ω) :
    ∃ R, IsDomainInverse (y.fixedOp z) R ∧ ‖R‖ ≤ y.S/(δ/2) := by
  apply y.b.solve z (Screen.iso.L y.s) (div_pos y.positive (half_pos y.pos))
  intro u
  have hh : δ/y.S*‖(u:UnitTorusL2)‖^2 ≤
      (⟪y.b.A z u,(u:UnitTorusL2)⟫_ℂ).re +
      (⟪Screen.corr y.a y.S (u:UnitTorusL2),(u:UnitTorusL2)⟫_ℂ).re := by
    have hg := y.gap z u
    rw [screened_apply,inner_add_left,Complex.add_re] at hg
    rw [y.corr_eq,div_mul_eq_mul_div,div_le_iff₀ y.positive,mul_comm _ y.S]
    exact hg
  have hh' := h.half y.pos hd y.positive _ hh
  rw [← Screen.corr_iso y.positive,y.corr_eq,div_mul_eq_mul_div,div_le_iff₀ y.positive,
    mul_comm _ y.S] at hh'
  change _ ≤ _ * (⟪Screen.iso.screened y.s (y.b.A z) u,(u:UnitTorusL2)⟫_ℂ).re
  rw [div_mul_eq_mul_div,le_div_iff₀ (half_pos y.pos),mul_comm _ (δ/2),
    screened_apply,inner_add_left,Complex.add_re]
  exact hh'

open Classical in
def fixedG (z : Ω) : UnitTorusOperator :=
  if h : Screen.Near y.a δ ∧ δ ≤ 1 then (y.fixed_solve h.1 h.2 z).choose else 0

theorem fixed_spec (h : Screen.Near y.a δ) (hd : δ ≤ 1) (z : Ω) :
    IsDomainInverse (y.fixedOp z) (y.fixedG z) ∧ ‖y.fixedG z‖ ≤ y.S/(δ/2) := by
  rw [fixedG,dif_pos (And.intro h hd)]
  exact (y.fixed_solve h hd z).choose_spec

theorem fixed_measurable (h : Screen.Near y.a δ) (hd : δ ≤ 1) :
    Measurable y.fixedG :=
  y.b.inverse_measurable (Screen.iso.L y.s) (fun z => (y.fixed_spec h hd z).1)

def base := cutoffGreenSymbol y.S 1

theorem base_pos : 0 < y.base := cutoffGreenSymbol_pos y.positive zero_lt_one

theorem base_eq : y.base = 1 - Real.exp (-y.S) := by
  simp [base,cutoffGreenSymbol,freeHeatSymbol]

def physicalMean (μ : Measure Ω) : ℝ :=
  let e := torusOperatorMode 1 (0 : Grid 4)
  ((∫ z, (⟪e,y.fixedG z e⟫_ℂ).re ∂μ) - y.base)/y.base^2


end Critical.Trajectory.FirstContact.Contact
