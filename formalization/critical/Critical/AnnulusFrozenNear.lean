import Critical.AnnulusFrozenPatch
import Critical.AnnulusBallSmall
import Critical.TransitFrozenCoupling

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFrozenNearFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


def FrozenActivation (k : ℕ) (D : ℝ) :=
  ∀ l < level s N θ k, ∀ i, (ν₀).real ((h₀).frozenCell l i) ≤ D

theorem frozen_price_uniform (hk : k ≤ endIndex) (hl : l < level s N θ k)
    (ha : d.FrozenActivation k (Real.exp (-(1/50)*A)))
    {F : (ℕ → Ω) → ℝ} (hb : Bound ν₀ 256 F D)
    (hf : ∀ᵐ z ∂d.frozenPointLaw k, ∀ x, d.frozenSensor hk X l z x ≤ F z)
    (he : 7^4*(D*Real.exp (-(A/12800))) ≤ (A^32)⁻¹*H) :
    d.FrozenPrice hk X l H c := by
  let G := fun z => ‖hb.measured.mk F z‖
  have hm : Measurable G := hb.measured.stronglyMeasurable_mk.measurable.norm
  have hn := hb.measured.ae_eq_mk
  have hg : Bound ν₀ 256 G D := hb.major hm.aestronglyMeasurable
    (hn.mono fun z hz => by unfold G; rw [hz,norm_norm])
  have ht : Guard (d.frozenPointLaw k) ((h₀).frozen_touch l) (fun z _ => G z) ((A^32)⁻¹*H) := by
    refine Guard.paid ((h₀).frozen_touch_measurable l) (hm.comp measurable_fst)
      (fun z _ => norm_nonneg _) (fun z => ⟨G z,fun _ => le_rfl⟩) ?_
    intro x
    have hu := mul_nonneg hb.pos (Real.exp_pos (-(A/12800))).le
    refine Bound.mono_measure (Bound.mono
      ((h₀).frozen_touch_sum l (by decide : (128:ℕ) ≠ 0)
        (hl.trans_le (s.scheduled d.fit d.small hk).bound) x hm hu ?_) he)
      Measure.restrict_le_self
    intro i
    apply Bound.indicator _ ((h₀).frozenCell_meas l i)
    apply hg.short
    rw [show -256*(A/12800) = -(1/50)*A by ring]
    exact ha l hl i
  obtain ⟨Y,hY,hy,h₁,h₂,h₃⟩ := ht
  refine ⟨∅,MeasurableSet.empty,measureReal_empty.trans_le (Real.exp_pos _).le,
    Y,hY,hy,h₁,h₂,?_⟩
  filter_upwards [hf,h₃,ae_mono (show d.frozenPointLaw k ≤ ν₀ from Measure.restrict_le_self) hn]
    with z hz ht he
  intro x hx
  exact (hz x).trans ((he.le.trans (le_abs_self _)).trans (ht x hx.1))

theorem frozen_price_near {r : ℕ} (hk : k ≤ endIndex) (hl : l < level s N θ k)
    (ht : t₀ ≤ A^o*s.grid.t 0) (hp : RateProbes s K) (hg : ‖w.2.1.2.1‖ ≤ 1) (hh : 0 ≤ H)
    (hK : sensorCost q K ≤ A) (hr : (1+allGain m K)^l ≤ A^(o*r))
    (hf : (σ₀)*shortSize s (v₀) ≤ A^a*H)
    (hw : Bound ν₀ 256 (h₀).width (A^5/s.startTime))
    (hu : Capped (d.frozenPointLaw k) 256 (d.frozenScaled hk X l) (Real.exp (A/25600)*H/s.startTime))
    (ha : d.FrozenActivation k (Real.exp (-(1/50)*A)))
    (hs : 7^4*(A^(o+o*r+a+7)*(Real.exp (A/25600)*H)*Real.exp (-(A/12800))) ≤ (A^32)⁻¹*H) :
    d.FrozenPrice hk X l H c := by
  let V := (1+allGain m K)^l*((σ₀)*shortSize s (v₀))
  let T := sensorCost q K*t₀
  have hc : 0 < (σ₀) := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have hV := allGain_nn m K
  have hv := shortSize_nn s (v₀)
  have hn := mul_nonneg hc.le hv
  have ht₁ := s.grid.pos (l+1)
  have ht₂ : 0 ≤ T := mul_nonneg (sensorCost_nn _ _) ht₁.le
  have hv₁ : 0 ≤ V := by unfold V; positivity
  obtain ⟨Y,hY,hy⟩ := hu
  have hm := (h₀).frozenSafe_meas (s.scheduled d.fit d.small hk).bound
  have hZ := (hw.scale V).add (hY.indicator hm) (by decide)
  rw [Real.norm_of_nonneg hv₁] at hZ
  have hF := hZ.scale T
  rw [Real.norm_of_nonneg ht₂] at hF
  have hb : (s.grid.t (l+1)) ≤ A^o * s.startTime := by rw [s.grid.start] at ht;exact ht
  have he := short_budget (by linarith only [s.large] : 2 ≤ A) hh ht₁ s.startTime_pos
    (by positivity) hn hY.pos hb hK hr hf le_rfl
  refine d.frozen_price_uniform hk hl ha (hF.mono he) ?_ hs
  filter_upwards [hy,ae_restrict_mem hm] with z hz hz'
  intro x
  refine ((h₀).frozen_short_bound (hl.trans_le (s.scheduled d.fit d.small hk).bound)
    hp hg z (v₀) (d.frozenMotion hk X l z) hc.le x).trans ?_
  rw [indicator_of_mem hz']
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hz) ht₂


end Board
end Gauge
end Critical.Shield.Method.Vary
