import Critical.RecordReality
import Critical.Meter

/-! Section 6. Return to the law of an anisotropic record at an
arbitrary observation radius. The reference for the heat exterior may
be reset separately from the principal matrix of the physical record. -/
noncomputable section
namespace Critical.Record.Band
open PAM4D FixedMass Readout MeasureTheory Filter Modes RealAxis
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1500000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {N D ξ a : ℝ} (b : Band φ W N D ξ a)

structure Observation where
  m : ℕ
  s : ℝ
  J : KineticMatrix
  cube : matrixCube J (1/8)
  rate : ξ/2 ≤ a
  log : Real.log 10 ≤ 4*(ξ*N)
  radius : 2*(ξ*N) ≤ s
  distance : b.layers.Prefix (Real.exp (-5*(ξ*N))) m (D*Real.exp (-7*(ξ*N)/2))
  atScale : ∀ ω, ∃ h : Run b.layers.layer ω b.layers.k b.layers.D b.layers.δ b.layers.B,
    h.a = matrixHeat J cube ∧
    h.t m ≤ HeatSymbol.time s ∧ HeatSymbol.time s ≤ (1+10*b.layers.δ/2)*h.t m

namespace Observation
variable {b} (y : b.Observation)
def symbol := matrixHeat y.J y.cube

theorem solve (ω : Ω × ℝ) :
    ∃ R, IsDomainInverse (y.symbol.screened y.s ((b.atLayer y.m).A ω)) R ∧
      ‖R‖ ≤ HeatSymbol.time y.s/(10*b.layers.δ) := by
  obtain ⟨p,hp,ht,hu⟩ := y.atScale ω
  have hd : 0 < 10*b.layers.δ := mul_pos (by norm_num) b.layers.aux.1
  apply (b.atLayer y.m).solve ω (y.symbol.L y.s) (div_pos (HeatSymbol.time_pos _) hd)
  intro u
  have he := p.evolution.at_radius y.distance.stop ht hu u
  have hl : Screen.corr (matrixHeat y.J y.cube) (HeatSymbol.time y.s) =
      y.symbol.L y.s := by
    rw [HeatSymbol.time,Screen.corr_radius _ (Real.exp_pos _),Real.log_exp,neg_neg]
    rfl
  rw [hp,Screen.level,hl] at he
  rw [LinearMap.add_apply,inner_add_left,Complex.add_re,div_mul_eq_mul_div,le_div_iff₀ hd,
    mul_comm _ (10*b.layers.δ)]
  rw [div_mul_eq_mul_div,div_le_iff₀ (HeatSymbol.time_pos _),mul_comm _ (HeatSymbol.time _)] at he
  exact he

def heat : b.Heat y.m y.s where
  symbol := y.symbol
  ref := matrixKinetic y.J y.cube
  principal := matrixKinetic_eq_heat y.cube
  G ω := (y.solve ω).choose
  measurable := (b.atLayer y.m).inverse_measurable (y.symbol.L y.s)
    (fun ω => (y.solve ω).choose_spec.1)
  inverse ω := (y.solve ω).choose_spec.1

section
variable {Z : Type} [MeasurableSpace Z] {Q : ProbabilityMeasure Z}
  {V : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Z)}
  {x : Band φ V N D ξ a}

def physical (h : x.Observation) : Return (x.p.law φ V) where
  Z := Z
  N := N
  ξ := ξ
  a := a
  D := D
  s := h.s
  spec := x.spec
  z := h.heat.z
  rate := h.rate
  log := h.log
  radius := h.radius
  realKernel := (x.p.reality φ V).mono fun _ hv => hv.fixed
  my := h.heat.law_meas
  mc := h.heat.cost_meas
  valid ω hω := ⟨x.initial ω hω,h.heat.good ω⟩
  path := x.path h.distance

end
end Observation
end Critical.Record.Band
