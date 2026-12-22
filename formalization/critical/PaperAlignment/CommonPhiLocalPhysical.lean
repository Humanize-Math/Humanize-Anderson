import PaperAlignment.CommonPhiLocalMoments
import PaperAlignment.CommonPhiLocalBudget
import PaperAlignment.CommonPhiLocalRadius

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiLocalPhysicalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def totalFee (q : Plan β) (B : ℝ) :=
  (meshRatio B + 4*q.setup.potential*(meshRatio B)^2)*|q.setup.loss.K| * q.setup.M

theorem totalFee_nonneg (q : Plan β) (hB : 0 ≤ B) : 0 ≤ totalFee q B := by
  have hh := q.setup.nonneg
  have hp := q.setup.bound
  unfold totalFee meshRatio
  positivity

theorem physical_insertions (hB : 0 ≤ B) (hE : 0 ≤ E)
    (he : totalFee q B*n*E ≤ (coupling i.strength i.ε)^2)
    (hj : j ≤ a.grid.k)
    (hf : ∀ l < j, ∀ x, (P₀).real ((η₀).fires l x) ≤ E) :
    i.ε^2 * |(η₀).barePrice j - (c-1)| ≤ (coupling i.strength i.ε)^2 ∧
    (i.ε^2)^2 * (4*(q.setup.potential/a.startTime))*((η₀).barePrice j-(c-1)) ≤
      (coupling i.strength i.ε)^2 := by
  have hr : 0 ≤ meshRatio B := by unfold meshRatio; positivity
  have hs : i.ε^2 ≤ meshRatio B * a.startTime := by
    have hh := mesh_start (a:=a) u.length
    rw [a.grid.start] at hh
    exact hh
  have hh : (j:ℝ) ≤ |q.setup.loss.K| * n := (Nat.cast_le.mpr hj).trans
    (a.grid.count.trans (mul_le_mul_of_nonneg_right (le_abs_self _) a.pos.le))
  have hx := ((η₀).price_distance j).trans ((η₀).mean_fee hE hj hf)
  rw [price_zero u] at hx
  exact local_budget a.startTime_pos (sq_pos_of_pos i.positive) hr (abs_nonneg _)
    a.pos.le q.setup.bound q.setup.nonneg hE hs hh hx he

include u in
theorem physical_lower (hi : i.length ≤ 2*n) :
    1 ≤ 2*n*(coupling i.strength i.ε)^2 := by
  have hh : Real.pi < coupling i.strength i.ε * Real.sqrt i.length := u.interior.strength.1
  have hp := pow_le_pow_left₀ (show (0:ℝ) ≤ 1 by norm_num)
    ((show 1 ≤ Real.pi by linarith only [Real.two_le_pi]).trans hh.le) 2
  rw [mul_pow,Real.sq_sqrt i.length_pos.le,one_pow,mul_comm _ i.length] at hp
  exact hp.trans (mul_le_mul_of_nonneg_right hi (sq_nonneg _))

include u in
theorem physical_mass (hD : 0 < D) (hC : 0 ≤ Cₘ) (hn : 64*Cₘ/D ≤ n)
    (hm : |c-1| ≤ Cₘ*(coupling i.strength i.ε)^2*(i.ε⁻¹)^2) :
    |c-1| ≤ D/i.ε^2 := by
  refine hm.trans ?_
  rw [inv_pow,div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  apply le_of_mul_le_mul_right _ a.pos
  rw [mul_assoc,mul_comm D]
  exact (mul_le_mul_of_nonneg_left u.coupling_bound hC).trans
    ((mul_comm _ _).trans_le ((div_le_iff₀ hD).mp hn))

end AnchorSite
end Critical.Shield.Prescribed
