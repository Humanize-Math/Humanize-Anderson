import PaperAlignment.CommonPhiPrefixFace
import PaperAlignment.CommonPhiPrefixPhase

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiPrefixCostFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

include u in
theorem price_absorb (C : ℝ) (hn : 4*C ≤ n) :
    C * Real.exp (-i.length) ≤ (coupling i.strength i.ε)^2 := by
  have he := i.length_pos
  have hl : 1 ≤ (coupling i.strength i.ε)^2*i.length := by
    have hh : Real.pi < coupling i.strength i.ε * Real.sqrt i.length := u.interior.strength.1
    have hp := pow_le_pow_left₀ (show (0:ℝ) ≤ 1 by norm_num)
      ((show 1 ≤ Real.pi by linarith only [Real.two_le_pi]).trans hh.le) 2
    rwa [mul_pow,Real.sq_sqrt he.le,one_pow] at hp
  have hr : C*i.length ≤ Real.exp i.length := by
    have hh : i.length/2 ≤ Real.exp (i.length/2) := by
      linarith only [Real.add_one_le_exp (i.length/2)]
    have hx := pow_le_pow_left₀ (by positivity) hh 2
    rw [sq (Real.exp _),←Real.exp_add,add_halves] at hx
    linarith only [hx,mul_le_mul_of_nonneg_right (hn.trans u.length) he.le]
  apply le_of_mul_le_mul_right _ he
  rw [mul_right_comm,Real.exp_neg,←div_eq_mul_inv]
  exact ((div_le_one (Real.exp_pos _)).mpr hr).trans hl

include u in
theorem prefix_cost {B₀ : ℝ} (hB : 0 ≤ B)
    (hn : 4*prefixCost q B ≤ n)
    (hv : (P₀).real (badSeed W φ B₀ i) ≤ Real.exp (-i.length)) :
    prefixCost q B * (P₀).real (badSeed W φ B₀ i) ≤ (coupling i.strength i.ε)^2 := by
  refine (mul_le_mul_of_nonneg_left hv ?_).trans (u.price_absorb _ hn)
  have he := q.setup.pos
  have hm := q.setup.bound
  unfold prefixCost meshRatio
  positivity

end AnchorSite
end Critical.Shield.Prescribed
