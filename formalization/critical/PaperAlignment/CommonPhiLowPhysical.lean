import PaperAlignment.CommonPhiLowBudget
import PaperAlignment.CommonPhiLowFace
import PaperAlignment.CommonPhiMicroRate

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiLowPhysicalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Alarm
variable {j : ℕ} (hj : j < terminalFace a) (hj' : j < a.grid.k)
local notation "τ" => a.grid.t (j+1)
local notation "α₀" => matrixHeat Gₐ u.matrix

include u hj in
theorem earlier_full : j+1 < a.grid.k := by
  by_contra hn
  have he : a.grid.logPoint (terminalFace a+1) ≤ a.grid.logPoint (j+1) := by
    rw [Mesh.logPoint,Mesh.logPoint,min_eq_right (not_lt.mp hn)]
    have hk : a.grid.k ≤ terminalFace a+1 :=
      (not_lt.mp hn).trans ((Nat.succ_le_of_lt hj).trans (Nat.le_succ _))
    rw [min_eq_right hk]
  exact (not_le_of_gt hj) (a.grid.first_le (u.arc.2.trans he))

include hs hj in
theorem earlier_caps (hA : 0 ≤ A) :
    |(η₀).capValue hj'.le (arcEnd a j)| ≤ 48*A/n ∧
    |(η₀).capValue hj'.le (arcStart a j)| ≤ 48*A/n := by
  have hu := (a.grid.logPoint_mono hj).trans u.arc.1
  have hv := (a.grid.logPoint_mono hj.le).trans u.arc.1
  exact ⟨(u.below_peak hj'.le (arcEnd a j) hu).trans (u.physical_peak hs hA),
    (u.below_peak hj'.le (arcStart a j) hv).trans (u.physical_peak hs hA)⟩

include hs hj in
/-- At every mesh point strictly before the anchor, heat smoothing at
that same radius makes the normalized constant response close to one. -/
theorem physical_low (hA : 0 ≤ A) :
    Integrable (fun y => smoothed (α₀) (τ) ((η₀).inverseAt hj' y)) (P₀) ∧
    (∫ y, smoothed (α₀) (τ) ((η₀).inverseAt hj' y) ∂(P₀)) ≤ lowCost q*(48*A/n) := by
  obtain ⟨h₁,h₂⟩ := u.earlier_caps hs hj hj' hA
  exact (η₀).low_face hj' (u.earlier_full hj) h₁ h₂

include hs hj in
theorem physical_high (hA : 0 ≤ A) :
    Integrable (fun y => highDefect (α₀) (τ) ((η₀).inverseAt hj' y)) (P₀) ∧
    readMode ((η₀).faceSecond hj')/(τ)^2 ≤
      1 + 2*(48*A/n) + lowCost q*(48*A/n) +
        (∫ y, highDefect (α₀) (τ) ((η₀).inverseAt hj' y) ∂(P₀)) := by
  obtain ⟨hi,hl⟩ := u.physical_low hs hj hj' hA
  refine high_price_mean (a.grid.pos (j+1)) ((η₀).inverseAt_integrable hj')
    ((η₀).faceSecond_integrable hj') ?_ ?_ hi hl
  · intro y
    rw [(η₀).inverseAt_eq]
    let Y := (η₀).faceValue hj'.le (arcEnd a j)
    let e := Mass.unitVector
    change (⟪e,Y.resolved y (Y.resolved y e)⟫_ℂ).re = ‖Y.resolved y e‖^2
    rw [←sym_screen _ _ _ _ Y.inverse y]
    exact (norm_sq_eq_re_inner (𝕜:=ℂ) _).symm
  · rw [(η₀).inverseAt_eq]
    exact (η₀).drift_cap hj'.le (arcEnd a j) (end_time hj')
      (u.earlier_caps hs hj hj' hA).1

end AnchorSite
end Critical.Shield.Prescribed
