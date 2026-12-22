import PaperAlignment.AnchorHistory
import PaperAlignment.DampedOuter

/-! The screened bare operator and the principal term at the readout
are independent.  The prescribed symbol is used at every stage and in
both exterior factors. -/
noncomputable section
namespace Critical.Shield.Prescribed
open Alarm
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set RealAxis
open RealAxis.HeatSymbol
open scoped FixedMass InnerProductSpace ContinuousMap
local instance commonPrescribedHeatFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

section
variable {Z : Type} [MeasurableSpace Z] {s δ σ : ℝ} {Gₐ : KineticMatrix}
  {hₐ : matrixCube Gₐ (1/8)}

structure Exposure (Z : Type) [MeasurableSpace Z] {Gₐ : KineticMatrix}
    (hₐ : matrixCube Gₐ (1/8)) (s δ : ℝ) where
  bare : Modes.Sample Z
  pos : 0 < δ
  lower : ∀ z, Screen.Lower (matrixHeat Gₐ hₐ) (Screen.form (bare.A z)) (time s) δ

namespace Exposure
variable (p : Exposure Z hₐ s δ)
local notation "a₀" => matrixHeat Gₐ hₐ

theorem gap (z : Z) (u : UnitTorusDomain) :
    δ*‖(u:UnitTorusL2)‖^2 ≤
      time s * (⟪(a₀).screened s (p.bare.A z) u,(u:UnitTorusL2)⟫_ℂ).re := by
  have he : Screen.corr a₀ (time s) = (a₀).L s := by
    rw [time,Screen.corr_radius a₀ (Real.exp_pos _),Real.log_exp,neg_neg]
  have hl := p.lower z u
  rw [Screen.level,he,Screen.form,Screen.mass] at hl
  rw [screened_apply,inner_add_left,Complex.add_re,← div_le_iff₀' (time_pos s),mul_div_right_comm]
  exact hl

theorem solve (z : Z) :
    ∃ R, IsDomainInverse ((a₀).screened s (p.bare.A z)) R ∧ ‖R‖ ≤ time s/δ := by
  apply p.bare.solve z ((a₀).L s) (div_pos (time_pos _) p.pos)
  intro u
  rw [div_mul_eq_mul_div,le_div_iff₀ p.pos,mul_comm _ δ]
  exact p.gap z u

def resolved (z : Z) := (p.solve z).choose

theorem inverse (z : Z) : IsDomainInverse ((a₀).screened s (p.bare.A z)) (p.resolved z) :=
  (p.solve z).choose_spec.1

theorem bound (z : Z) : ‖p.resolved z‖ ≤ time s/δ := (p.solve z).choose_spec.2

theorem measurable : Measurable p.resolved := p.bare.inverse_measurable ((a₀).L s) p.inverse

def model : Modes.Sample Z := (a₀).effective s p.bare p.resolved p.measurable p.inverse
  (matrixKinetic Gₐ hₐ)

def display (σ : ℝ) (z : Z) : RealAxis.Sample where
  A := p.bare.A z
  B := p.bare.A z
  H := p.model.A z
  DA := p.bare.atDamping σ z
  DB := p.bare.atDamping σ z
  DH := p.model.atDamping σ z
  W := (a₀).shortGreen s
  P := (a₀).halfHeat s

def data (σ : ℝ) (z : Z) : HeatData (p.display σ z) s where
  d := a₀
  short_mode := (a₀).shortGreen_mode s
  heat_mode := (a₀).halfHeat_mode s
  R := p.resolved z
  screen := p.inverse z
  effective f := by
    change (matrixKinetic Gₐ hₐ).D f + -((a₀).F s ((p.resolved z - (a₀).shortGreen s)
      ((a₀).F s (f:UnitTorusL2)))) = _
    rw [matrixKinetic_eq_heat,← sub_eq_add_neg]
    rfl

theorem valid (Y : ℝ) (z : Z) :
    RealAxis.Good (p.display (Real.exp (-5*Y)) z) s Y :=
  ⟨p.bare.atDamping_spec _ (Real.exp_pos _) z,
    p.bare.atDamping_spec _ (Real.exp_pos _) z,
    p.model.atDamping_spec _ (Real.exp_pos _) z,⟨p.data _ z⟩⟩

end Exposure
end

section
variable {β : ℝ} {L B N c x : ℝ} {i : Cutoff}

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) {q : Seed.Plan β} (m : Method q.setup)
  {G Gₐ : KineticMatrix} (hG : matrixCube G (1/8)) (hₐ : matrixCube Gₐ (1/8))
  (hn : 0 < (⌊i.length⌋₊:ℝ)) (r : Mesh q.setup N (micro L B i))
  (fit : Fits q.setup N ⌊i.length⌋₊ m.width.B)
  (start : Start φ (Seed.copy W 0) q.setup L B N i)
  (hp : Principal (matrixKinetic G hG)) (hm : |c-1| ≤ L/i.ε^2)
  (hnear : ∀ j k, |G j k - Gₐ j k| ≤ ((⌊i.length⌋₊:ℝ)^4)⁻¹)
  (hb : 32*((⌊i.length⌋₊:ℝ)^4)⁻¹ ≤ 10*q.setup.δ/8)

/-- Apply the off-diagonal readout to the actual tape including its last face. -/
def exposed (x : ℝ) {j : ℕ} (hj : j ≤ r.k) {y : ℝ} (hy : y ∈ r.arc j) :
    Exposure (Space Ω) hₐ (-y) (10*q.setup.δ) where
  bare := (physical W φ m L B N i c x hG hₐ hn r).pre j
  pos := mul_pos (by norm_num) q.setup.pos
  lower z := (physical_both W φ m hG hₐ hn r fit start hp hm hnear hb x z j hj _
    (r.onArc hj hy).before (r.onArc hj hy).after).1

#print axioms exposed
#print axioms Exposure.valid
end
end Critical.Shield.Prescribed
