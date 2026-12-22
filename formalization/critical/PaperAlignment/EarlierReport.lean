import PaperAlignment.EarlierNormalize

/-! Polynomial absolute integral of the physical coefficients in the earlier report. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 920000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces


open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)


open Shot
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem return_input (a b : Contact (ℕ → Ω) β) (z : ℕ → Ω) (x : UnitTorus) :
    Shot.returned a b z (Shot.normalPulse a x) = ((a.base⁻¹:ℝ):ℂ) •
      Shot.returned a b z (Reading.pulse a x) := by
  unfold Shot.returned Shot.normalPulse Reading.pulse
  rw [map_smul,map_smul,smul_sub]


theorem old_pair (hi : i ≤ endIndex) (X : TangentV) (z : ℕ → Ω) (p : PT) :
    let a := d.point e
    let b := d.site hi
    let input (x : UnitTorus) := returned a b z (normalPulse a x)
    d.pointOld e hi X z p =
      ((a.S^3*b.base^2:ℝ):ℂ)*⟪input p.1,d.current hi hi X z (input p.2)⟫_ℂ := by
  dsimp only [pointOld]
  rw [return_input,return_input,map_smul,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,Complex.ofReal_mul,Complex.ofReal_div,div_eq_mul_inv,←Complex.ofReal_inv,
    ←inv_pow,Complex.ofReal_pow ((d.point e).base⁻¹)]
  ring

variable {d} in
theorem ColumnsAt.report {hi : i ≤ endIndex} {e : s.Shot y} {g : TrueRule q}
    {z z' : ℕ → Ω} {p : PT} (h : ∀ u ∈ ({p.1,p.2} : Set UnitTorus), ColumnsAt (d:=d) e hi g u z z')
    (hu : Alarm.Thermal.Slender y) (hn : (d.point e).S/(d.site hi).S ≤ A^n) (X : TangentV) :
    let b := d.site hi
    let a := d.point e
    let T := d.current hi hi X z
    ∃ V : PT → ℂ, PriceKernel p (Real.exp y) g.κ ((legMass g.hκ*g.L)^2 * A^(n*5+6)) V ∧
      ‖d.pointOld e hi X z p - ∫ u, V u * Reading.report b.positive T u ∂ν₂‖ ≤
        pulseLoss a.S b.S (g.L*A^2) A g.γ*(b.S*‖T‖) := by
  intro b a T
  have ha := a.positive
  have hb := b.positive
  have hA := s.pos
  have hL := g.hL
  have hg := g.hγ
  have hr := Real.exp_pos y
  have ht := Shot.Tariff.right b
  have he : Real.exp (-(g.γ*A^2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  obtain ⟨K,hK,hh⟩ := ShellBill.coefficient (p:=p) hr hu.1 g.hκ
    (by positivity : 0 < g.L*A^3/b.S^2) he (h p.1 (by simp)).1 (h p.2 (by simp)).1
  obtain ⟨V,hV,hv⟩ := coeff_normalize hb (show 0 ≤ a.S^3*b.base^2 by positivity) hK hh
  refine ⟨V,hV.raise (coeff_scale hA.le hr (d.point_time e) hb ht hn),?_⟩
  rw [d.old_pair]
  exact (hv T).trans (coeff_loss ha hb ht (norm_nonneg _))

end Board
end Gauge
end Critical.Shield.Method.Vary