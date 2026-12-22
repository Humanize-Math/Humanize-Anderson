import PaperAlignment.EarlierDifference
import PaperAlignment.EarlierReport

/-! Genuine comparison of the normalized earlier integral, before changing its input tensor. -/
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


local notation "UV" => UnitTorusL2
variable {d} in
theorem ColumnsAt.compare {hi : i ≤ endIndex} {e : s.Shot y} {g : TrueRule q}
    {z z' : ℕ → Ω} {p : PT} (h : ∀ u ∈ ({p.1,p.2} : Set UnitTorus), ColumnsAt (d:=d) e hi g u z z')
    (h' : ColumnsAt (d:=d) e hi g p.1 z' z)
    (hu : Alarm.Thermal.Slender y) (hn : (d.point e).S/(d.site hi).S ≤ A^n)
    {x : UnitTorus} {R : ℝ} (hR : 0 ≤ R) (hx : dist x p.1 ≤ R/240)
    (hx' : dist x p.2 ≤ R/240)
    (hj : ∀ v : UnitTorusDomain, Screen.Supported v (testing (R/5) x) →
      s.potentialAt (s.grid.firstFace y) w z (v:UV) =
        s.potentialAt (s.grid.firstFace y) w z' (v:UV))
    (hi' : ∀ v : UnitTorusDomain, Screen.Supported v (testing (R/5) x) →
      s.potentialAt (ind i) w z (v:UV) = s.potentialAt (ind i) w z' (v:UV)) :
    let b := d.site hi
    let a := d.point e
    let input (v : ℕ → Ω) (u : UnitTorus) := returned a b v (normalPulse a u)
    let pair (v : ℕ → Ω) (T : Op) := ((a.S^3*b.base^2:ℝ):ℂ)*⟪input v p.1,T (input v p.2)⟫_ℂ
    let fee := ((legMass g.hκ*g.L)^2 * A^(n*5+6))*Real.exp (-(g.α*(R/Real.exp y)))
    ∃ V W : PT → ℂ, PriceKernel p (Real.exp y) g.κ fee V ∧ PriceKernel p (Real.exp y) g.κ fee W ∧
      ∀ T : Op,
      ‖pair z T - pair z' T - ((∫ u, V u * Reading.report b.positive T u ∂ν₂) +
        (∫ u, W u * Reading.report b.positive T u ∂ν₂))‖ ≤
        2*(pulseLoss a.S b.S (g.L*A^2) A g.γ*(b.S*‖T‖)) := by
  intro b a input pair fee
  have ha := a.positive
  have hb := b.positive
  have hA := s.pos
  have hL := g.hL
  have hg := g.hγ
  have hα := g.hα
  have hr := Real.exp_pos y
  have ht := Shot.Tariff.right b
  have he : Real.exp (-(g.γ*A^2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have he' : Real.exp (-(g.α*(R/Real.exp y))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  obtain ⟨V,W,hV,hW,hh⟩ := ShellBill.difference (p:=p) hb (show 0 ≤ a.S^3*b.base^2 by positivity)
    hr hu.1 g.hκ (by positivity : 0 < g.L*A^3/b.S^2) he (Real.exp_pos _) he'
    h'.1 (h p.2 (by simp)).1 ((h p.1 (by simp)).2 x R hR hx hj hi')
      ((h p.2 (by simp)).2 x R hR hx' hj hi')
  have hf := mul_le_mul_of_nonneg_right
    (coeff_scale (L:=g.L) (B₀:=legMass g.hκ) hA.le hr (d.point_time e) hb ht hn)
    (Real.exp_pos (-(g.α*(R/Real.exp y)))).le
  refine ⟨V,W,hV.raise hf,hW.raise hf,?_⟩
  intro T
  exact (hh T).trans (mul_le_mul_of_nonneg_left (coeff_loss ha hb ht (norm_nonneg _)) (by norm_num))

end Board
end Gauge
end Critical.Shield.Method.Vary