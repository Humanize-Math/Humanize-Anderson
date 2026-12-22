import PaperAlignment.CommonPhiQuietPrice

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiQuietArcFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}

local notation "Input" => ℝ × State × State
open Method
local notation "P₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Q₀" => (Method.supply P)

open Tangent VaryMatrix Lifts Tangent.Radii
open scoped ContinuousMap
namespace AnchorSite
variable {i : Cutoff} (p : AnchorSite a i x Gₐ) {θ : ℝ} (fit : Fit n n θ) (hβ : β ≤ 1/100)
local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "endIndex" => Tangent.Radii.count n n θ
local notation "rad" => Tangent.Radii.radius n n θ
local notation "ρ₀" => p.interior.phiPlane p.lower p.upper p.matrix

variable {A Cₘ x₀ : ℝ} {M' : KineticMatrix} {c : ℝ}
  (u : AnchorSite a i (center i c M') Gₐ)
  (hs : Delayed.Site a A x₀ Cₘ i c Gₐ M')
local notation "η₀" => u.interior.phiPlane u.lower u.upper u.matrix


open PhiPlane Micro

variable {j : ℕ}

include u in
theorem quiet_scale (hB : 1 ≤ B) (hj : j ≤ a.grid.k) (ht : a.grid.t j ≤ 2*a.startTime)
    (v : a.grid.arc j) : time (-v.val) ≤ i.ε^2 ∧ time (-v.val)*|c-1| ≤ 1 := by
  have hu : time (-v.val) ≤ 3*a.startTime := by
    refine (a.grid.onArc hj v.property).after.trans ?_
    have hh := q.setup.pos
    refine (mul_le_mul_of_nonneg_left ht (by positivity)).trans ?_
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [q.setup.small]) a.startTime_pos.le
  have he : a.startTime*(1/i.ε^2) ≤ 1/8 := by
    rw [Seed.inv_sq]
    refine le_trans (b:=a.startTime*(|(center i c M').1-1| + B*Real.exp (2*i.length))) ?_
      u.interior.allowed.clip
    exact mul_le_mul_of_nonneg_left ((le_mul_of_one_le_left (Real.exp_pos _).le hB).trans
      (le_add_of_nonneg_left (abs_nonneg _))) a.startTime_pos.le
  rw [mul_one_div,div_le_iff₀ (sq_pos_of_pos i.positive)] at he

  refine ⟨by linarith only [hu,he,sq_nonneg i.ε],?_⟩
  have he : a.startTime*|c-1| ≤ 1/8 := by
    refine le_trans (b:=a.startTime*(|(center i c M').1-1| + B*Real.exp (2*i.length))) ?_
      u.interior.allowed.clip
    have hh : 0 ≤ B := zero_le_one.trans hB
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) a.startTime_pos.le
  refine (mul_le_mul_of_nonneg_right hu (abs_nonneg _)).trans ?_

  linarith only [he]

theorem quiet_arc (b : Bank) (hb : m.probes = b.tests) (hH : 4 ≤ m.H)
    (hδ : 6*(10*q.setup.δ) ≤ 1/4) (hB : 1 ≤ B) (hj : j ≤ a.grid.k)
    (ht : a.grid.t j ≤ 2*a.startTime) (v : a.grid.arc j) {D : ℝ} (hC : 0 ≤ Cₘ)
    (hg : ∀ l k, M' l k = M' k l)
    (hd : ∀ x, ‖initialNoiseTest φ i.positive x‖ ≤ D/i.ε^2)
    (hm : |c-1| ≤ Cₘ*(coupling i.strength i.ε)^2*(i.ε⁻¹)^2) :
    |(η₀).capValue hj v| ≤
      (Cₘ+(D^2+Cₘ)/(10*q.setup.δ))*(coupling i.strength i.ε)^2 := by
  have hh := (η₀).cap_linear hj v
  dsimp only at hh
  obtain ⟨hp,hs⟩ := (η₀).quiet_values b hb hH hδ hj ht
  rw [hp,hs,price_zero u] at hh
  obtain ⟨hl,hu⟩ := u.quiet_scale hB hj ht v
  exact initial_scalar (time_pos _) (mul_pos (by norm_num) q.setup.pos) i.positive
    (sq_nonneg _) hC hl hm hu
    (u.size_initial hg hd) hh

end AnchorSite
end Critical.Shield.Prescribed
