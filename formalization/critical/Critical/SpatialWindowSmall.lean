import Critical.SpatialWindowCost

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialWindowSmallFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}


open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus


variable {k : ℕ}


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)



open Shot.Backheat Room

variable {i l n f o : ℕ} {η b ε D κ c : ℝ}
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => s.grid.t (l+1)
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)
local notation "E₀" => Real.exp (c*A)*H

open Even
variable {E : Set (ℕ → Ω)} {a v : ℕ} {u γ : ℝ}
local notation "μ₀" => Measure.restrict (ν₀) (Room.frozenSafe (h₀) (level s N θ k))
local notation "entryOrder" => Board.order (window) (raise)



local instance spatialWindowSmallSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialWindowSmallBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

variable {D : ℕ}
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
local notation "range₀" => m.dependency*(⌊A⌋₊:ℝ)*Real.sqrt (t₀)



def stripRate (δ : ℝ) : ℝ := 256*δ

def ShiftBudget (A : ℝ) (r D : ℕ) (δ : ℝ) :=
  ∀ {σ H : ℝ}, 0 < σ → 0 ≤ H → σ ≤ Real.exp (13*A)*H →
    (σ*strip (stripRate δ) A)*(A^(4*D+15)*(A^(r+13)*H/σ)+2*Real.exp (-15*A)) ≤
      Real.exp (δ*A/2)*H

theorem shift_budget (r D : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ A in atTop, ShiftBudget A r D δ := by
  let k := 4*D+15 + (r+13)
  have he := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑k) (δ/4)
    (by positivity)).eventually (ge_mem_nhds (show (0:ℝ) < 1 by norm_num))
  have ht := tendsto_id.const_mul_atTop hδ
  filter_upwards [he,eventually_ge_atTop (1:ℝ),ht.eventually (eventually_ge_atTop 8)] with A hs hA hd₀
  change 8 ≤ δ*A at hd₀
  intro σ H hσ hH hl
  have ha : 1 ≤ A := by linarith
  have hk : A^k ≤ Real.exp (δ*A/4) := by
    have hh : A^k*Real.exp (-(δ/4)*A) ≤ 1 := by
      simpa only [Real.rpow_natCast] using hs
    rw [neg_mul,Real.exp_neg,←div_eq_mul_inv,div_le_one (Real.exp_pos _)] at hh
    exact hh.trans_eq (by congr 1;ring)
  have ht : strip (stripRate δ) A ≤ Real.exp (δ*A/8) := by
    rw [strip,Real.exp_le_exp,stripRate,offsetGain]
    linarith only [mul_le_mul_of_nonneg_right (min_le_right 1 (256*δ)) (zero_le_one.trans hA)]
  have hw : (2:ℝ)*Real.exp (-2*A) ≤ 1 := by
    rw [neg_mul,Real.exp_neg,←div_eq_mul_inv,div_le_one (Real.exp_pos _)]
    linarith only [hA,Real.add_one_le_exp (2*A)]
  have hb : σ*(2*Real.exp (-15*A)) ≤ H := by
    refine (mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ 2*Real.exp (-15*A))).trans ?_
    rw [show (Real.exp (13*A)*H)*(2*Real.exp (-15*A)) =
      (2*(Real.exp (13*A)*Real.exp (-15*A)))*H by ring,← Real.exp_add,
      show 13*A + -15*A = -2*A by ring]
    exact mul_le_of_le_one_left hH hw
  have hz : σ*(A^(4*D+15)*(A^(r+13)*H/σ)) = A^k*H := by
    unfold k
    rw [pow_add A (4*D+15) (r+13)]
    field_simp
    ring
  have hd : 2*Real.exp (δ*A/8)*Real.exp (δ*A/4) ≤ Real.exp (δ*A/2) := by
    have hf : 2 ≤ Real.exp (δ*A/8) :=
      le_trans (by linarith only [hd₀]) (Real.add_one_le_exp _)
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hf (Real.exp_pos _).le)
      (Real.exp_pos _).le).trans_eq ?_
    rw [←Real.exp_add,←Real.exp_add]
    congr 1
    ring
  rw [mul_comm σ, mul_assoc, mul_add σ,hz]
  have h₁ := mul_le_mul_of_nonneg_right hk hH
  have h₂ := hb.trans (le_mul_of_one_le_left hH
    (Real.one_le_exp_iff.mpr (by linarith only [hd₀] : 0 ≤ δ*A/4)))
  refine (mul_le_mul ht (add_le_add h₁ h₂) (by positivity) (Real.exp_pos _).le).trans ?_
  rw [←two_mul,←mul_assoc, mul_comm _ (2:ℝ),← mul_assoc]
  exact mul_le_mul_of_nonneg_right hd hH

end Board
end Gauge
end Critical.Shield.Method.Vary
