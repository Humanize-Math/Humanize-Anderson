import PaperAlignment.CommonPhiPrefixCost
import PaperAlignment.CommonPhiPrefixScalar

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiPrefixArcFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {R D B₀ : ℝ} {j : ℕ}

include u in
theorem prefix_scale (hB : 1 ≤ B₀) (hC : 0 ≤ Cₘ)
    (hm : |c-1| ≤ Cₘ*(coupling i.strength i.ε)^2*(i.ε⁻¹)^2)
    (hR : 0 < R) (hR' : R*(B₀+Cₘ) ≤ 1/4)
    (hj : j ≤ a.grid.k) (ht : a.grid.t j ≤ R*i.ε^2)
    (v : a.grid.arc j) : time (-v.val) ≤ i.ε^2 ∧ time (-v.val)*|c-1| ≤ 1 := by
  have hh : time (-v.val) ≤ 2*R*i.ε^2 := by
    refine (a.grid.onArc hj v.property).after.trans ?_
    have he := q.setup.pos
    rw [mul_assoc]
    exact mul_le_mul (by linarith only [q.setup.small]) ht (a.grid.pos _).le (by norm_num)
  have he : 2*R*Cₘ ≤ 1 := by
    linarith only [hR',mul_nonneg hR.le (zero_le_one.trans hB)]
  have he' : 2*R ≤ 1 := by
    linarith only [hR',mul_nonneg hR.le hC,mul_le_mul_of_nonneg_left hB hR.le]
  refine ⟨hh.trans (mul_le_of_le_one_left (sq_nonneg _) he'),?_⟩
  have hq : (coupling i.strength i.ε)^2 ≤ 1 := by
    apply le_of_mul_le_mul_right _ a.pos
    rw [one_mul]
    exact u.coupling_bound.trans (by linarith only [a.large])
  have hc : |c-1| ≤ Cₘ/i.ε^2 := by
    refine hm.trans ?_
    rw [inv_pow,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC hq) (by positivity)
  have hp := sq_pos_of_pos i.positive
  refine (mul_le_mul hh hc (abs_nonneg _) (by positivity)).trans ?_
  rw [mul_assoc,mul_div_cancel₀ _ hp.ne']
  exact he

theorem prefix_arc (b : Bank) (hb : m.probes = b.tests) (hH : 4 ≤ m.H)
    (hδ : 6*(10*q.setup.δ) ≤ 1/4) (hB : 1 ≤ B₀) (hB' : B₀ ≤ B)
    (hC : 0 ≤ Cₘ) (hm : |c-1| ≤ Cₘ*(coupling i.strength i.ε)^2*(i.ε⁻¹)^2)
    (hg : ∀ l k, M' l k = M' k l)
    (hR : 0 < R) (hR' : R*(B₀+Cₘ) ≤ 1/4)
    (hn : 4*prefixCost q B ≤ n)
    (hv : (P₀).real (badSeed W φ B₀ i) ≤ Real.exp (-i.length))
    (hd : ∀ x, ‖initialNoiseTest φ i.positive x‖ ≤ D/i.ε^2)
    (hj : j ≤ a.grid.k) (ht : a.grid.t j ≤ R*i.ε^2) (v : a.grid.arc j) :
    |(η₀).capValue hj v| ≤
      (Cₘ+(D^2+Cₘ)/(10*q.setup.δ)+1)*(coupling i.strength i.ε)^2 := by
  obtain ⟨hs,ha⟩ := u.prefix_scale hB hC hm hR hR' hj ht v
  have hh := (η₀).prefix_linear u.length hj v hs (badSeed_measurable W φ B₀ i)
    (u.prefix_agree hg b hb hH hδ (zero_le_one.trans hB) hB' hC hm hR hR' hj ht)
  dsimp only at hh
  rw [price_zero u] at hh
  have hx : 0 ≤ (η₀).bareSize 0 := integral_nonneg (fun _ => sq_nonneg _)
  exact prefix_scalar (time_pos _) (mul_pos (by norm_num) q.setup.pos) i.positive
    (sq_nonneg _) hC hs hm ha hx (u.size_initial hg hd)
    (u.prefix_cost (zero_le_one.trans (hB.trans hB')) hn hv) hh

end AnchorSite
end Critical.Shield.Prescribed
