import Critical.AnnulusFrozenPaid
import Critical.AnnulusFrozenJumpMeas
import Critical.AnnulusFrozenFar

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFrozenJumpFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

private theorem frozen_paid {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {f g : Z → ℝ} {a b e : ℝ} {T : Z → ℂ}
    (hf : Even.Capped μ 128 f e) (hg : Even.Capped μ 128 g (H/2/b))
    (ha : 0 ≤ a) (hb : 0 < b) (he : a*e ≤ H/2)
    (hT : AEStronglyMeasurable T μ)
    (h : ∀ᵐ z ∂μ, ‖T z‖ ≤ a*f z + b*g z) :
    eLpNorm T 128 μ ≤ ENNReal.ofReal H := by
  obtain ⟨F,hF,hf⟩ := hf
  obtain ⟨G,hG,hg⟩ := hg
  have hx := (hF.scale a).add (hG.scale b) (by decide)
  rw [Real.norm_of_nonneg ha,Real.norm_of_nonneg hb.le,mul_div_cancel₀ _ hb.ne'] at hx
  have hy : Even.Capped μ 128 T (a*e+H/2) := by
    refine ⟨_,hx,?_⟩
    filter_upwards [hf,hg,h] with z h₁ h₂ h₃
    exact h₃.trans (add_le_add (mul_le_mul_of_nonneg_left
      (le_trans (le_abs_self _) h₁) ha) (mul_le_mul_of_nonneg_left
        (le_trans (le_abs_self _) h₂) hb.le))
  simpa only [Nat.cast_ofNat] using ((hy.bound hT).mono (by linarith only [he] :
    a*e+H/2 ≤ H)).upper

theorem frozen_jump_paid (hj : j < endIndex) (hr : Regime C N θ)
    (hh : 0 ≤ H)
    (hc : 64*(Reading.pulseCost/β) ≤ A)
    {E : ℝ} (he : 0 ≤ E) (he' : E ≤ 1)
    (hs : Even.Capped ν₀ 128 (fun z => d.frozenSpent hj z X * E)
      (Real.exp (-(16:ℝ)*A)*H))
    (hedge : ∀ z x, Edge (d.frozenSite (j:=j+1) hj) z x
      (A^2*Real.sqrt (d.frozenSite (j:=j+1) hj).S) E)
    (h : d.FrozenPaid X j H) (x : PT) :
    eLpNorm (d.frozenJump hj X x) 128 (d.frozenPointLaw (j+1)) ≤ ENNReal.ofReal (jumpLimit N H) := by
  obtain ⟨a,ha,h₁⟩ := h hj x.2
  have he₁ := Reading.pulseCost_nn
  have he₂ := q.beta
  have ht : H ≤ Real.exp (13*A)*H :=
    le_mul_of_one_le_left hh (Real.one_le_exp_iff.mpr (by linarith only [s.pos]))
  refine frozen_paid (hs.mono_measure Measure.restrict_le_self) h₁ ?_ (coefficient_pos q.beta)
    (jump_far q.beta hc hr.ready.large d.fit.low hh ht) (d.frozen_jump_meas hj hr X x) ?_
  · positivity
  filter_upwards [d.frozen_jump_patch (X:=X) hj hr x,ha] with z hz hA
  have hp := (d.frozenSite (j:=j+1) hj).positive
  have hu : (d.frozenSite (j:=j+1) hj).S ≤ 1 :=
    under ((d.radius_upper (show j+1 ≤ endIndex from hj)).trans (by linarith only [s.pos]))
  refine (hz _ E hA (hedge z x.2)).trans (patch_split q.beta hp.le hu
    (norm_nonneg _) he he' (mul_nonneg (Shot.factor_pos _ _ _ _).le ?_))
  exact Finset.sum_nonneg fun l hl => mul_nonneg
    (div_nonneg q.setup.nonneg (s.grid.pos _).le) (hA l hl).1


end Board
end Gauge
end Critical.Shield.Method.Vary
