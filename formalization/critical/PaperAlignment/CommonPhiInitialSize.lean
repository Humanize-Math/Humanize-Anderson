import Critical.ContactArcDiagonal
import PaperAlignment.CommonPhiInitialIntegral
import PaperAlignment.CommonPhiMicroSeed

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiInitialSizeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open PhiPlane Micro Alarm

variable (hg : ∀ l k, M' l k = M' k l)
include hg in
theorem size_initial {D : ℝ} (hd : ∀ x, ‖initialNoiseTest φ i.positive x‖ ≤ D/i.ε^2) :
    (η₀).bareSize 0 ≤ (coupling i.strength i.ε)^2*(D/i.ε^2)^2+(c-1)^2 := by
  obtain ⟨hi,hc,_⟩ := center_data u hg
  have hh (y : ℕ → Ω) : (η₀).phase 0 (restore W y) =
      -initialEffectivePotential B i.strength i.ε (c-1)
        (Resampling.field φ (Seed.copy W 0) i (restore W y)) := by
    unfold PhiPlane.phase PhiPlane.stage
    rw [(η₀).toPosition.phiIdentify u.interior.allowed (neg_neg _) rfl u.matrix]
    change u.interior.allowed.base.V _ = _
    rw [Allowed.base,Seed.potential,hi,hc]
  unfold bareSize
  simp_rw [hh,restore_field,ContinuousLinearMap.neg_apply,norm_neg]
  exact Alarm.Mass.integral_initialPotential_norm_sq_bound φ (Seed.copy W 0)
    (a.start 0).hb.le _ i.positive _ _ hd

include u in
theorem initial_radius (hB : 1 ≤ B) (v : a.grid.arc 0) :
    time (-v.val) ≤ i.ε^2 := by
  have hu : time (-v.val) ≤ (1+10*q.setup.δ/2)*a.grid.t 0 :=
    (a.grid.onArc (Nat.zero_le _) v.property).after
  rw [a.grid.start] at hu
  change time (-v.val) ≤ (1+10*q.setup.δ/2)*a.startTime at hu
  have he : a.startTime*(1/i.ε^2) ≤ 1/8 := by
    rw [Seed.inv_sq]
    refine le_trans (b:=a.startTime*(|(center i c M').1-1| + B*Real.exp (2*i.length))) ?_
      u.interior.allowed.clip
    exact mul_le_mul_of_nonneg_left ((le_mul_of_one_le_left (Real.exp_pos _).le hB).trans
      (le_add_of_nonneg_left (abs_nonneg _))) a.startTime_pos.le
  rw [mul_one_div,div_le_iff₀ (sq_pos_of_pos i.positive)] at he
  have hh := q.setup.small
  have hl := mul_le_mul_of_nonneg_right hh a.startTime_pos.le
  linarith only [hu,he,hl,sq_nonneg i.ε]

end AnchorSite
end Critical.Shield.Prescribed
