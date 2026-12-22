import PaperAlignment.CommonPhiLocalPhysical
import PaperAlignment.CommonPhiLocalScalar

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiLocalArcFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {D T E : ℝ} {j : ℕ}

def arcFee (q : Plan β) (Cₘ D T : ℝ) :=
  (2*T)*(Cₘ+1)+(2*T)^2*(2*(D^2+Cₘ^2)+1)/(10*q.setup.δ)

theorem local_arc (hg : ∀ l k, M' l k = M' k l)
    (hB : 0 ≤ B) (hT : 0 < T) (hE : 0 ≤ E)
    (hm : |c-1| ≤ Cₘ*(coupling i.strength i.ε)^2*(i.ε⁻¹)^2)
    (he : totalFee q B*n*E ≤ (coupling i.strength i.ε)^2)
    (hd : ∀ x, ‖initialNoiseTest φ i.positive x‖ ≤ D/i.ε^2)
    (hj : j ≤ a.grid.k) (ht : a.grid.t j ≤ T*i.ε^2)
    (hf : ∀ l < j, ∀ x, (P₀).real ((η₀).fires l x) ≤ E) (v : a.grid.arc j) :
    |(η₀).capValue hj v| ≤ arcFee q Cₘ D T*(coupling i.strength i.ε)^2 := by
  obtain ⟨hl,hu⟩ := u.physical_insertions hB hE he hj hf
  have hh : time (-v.val) ≤ 2*T*i.ε^2 := by
    refine (a.grid.onArc hj v.property).after.trans ?_
    rw [mul_assoc]
    exact mul_le_mul (by linarith only [q.setup.small]) ht (a.grid.pos _).le (by norm_num)
  have hc : i.ε^2*|c-1| ≤ Cₘ*(coupling i.strength i.ε)^2 := by
    refine (mul_le_mul_of_nonneg_left hm (sq_nonneg _)).trans ?_
    rw [mul_left_comm,inv_pow,mul_inv_cancel₀ (sq_pos_of_pos i.positive).ne',mul_one]
  have hq : (coupling i.strength i.ε)^2 ≤ 1 := by
    apply le_of_mul_le_mul_right _ a.pos
    rw [one_mul]
    exact u.coupling_bound.trans (by linarith only [a.large])
  have hs := (η₀).mean_size hj
  rw [price_zero u] at hs
  have hx : 0 ≤ (η₀).bareSize j := integral_nonneg (fun _ => sq_nonneg _)
  have hz := initial_square i.positive (sq_nonneg _) hq hm (u.size_initial hg hd)
  exact local_scalar (time_pos _) (mul_pos (by norm_num) q.setup.pos)
    (sq_pos_of_pos i.positive) (by positivity : 0 ≤ 2*T) hh hc hz hx hs hl hu
    ((η₀).cap_linear hj v)

end AnchorSite
end Critical.Shield.Prescribed
