import Critical.TransitArcGreenOutside
import Critical.TangentStartTape
import Critical.CollarAnnulus
import Critical.TransitHeatSupport
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcGreenBareFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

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

namespace Room


set_option Elab.async false
open Shot Alarm.OffBall
variable {η C T t : ℝ}


variable (h : s.Room w)
open Critical.Collar
open Metric
local notation "UV" => UnitTorusL2
local notation "Dom" => UnitTorusDomain
variable {x : UnitTorus} {R r ρ : ℝ} {f : UV}


variable [StandardBorelSpace Ω]
local notation "lawB" => Board.insideRefresh W x ρ

theorem initial_exterior (hk : 0 < s.grid.k) (hr : ρ + m.padding φ h.data.i s.grid 0 < R) :
    ∀ᵐ z ∂(lawB), ∀ f : UV,
      (∀ᵐ a ∂(volume : Measure UnitTorus), dist a x ≤ R → f a = 0) →
      s.potentialAt 0 w z.1 f = s.potentialAt 0 w z.2 f := by
  let V (t : Fin (0+2) → FieldSample) := clampedPotential B h.data.i.strength h.data.i.ε (t 0) -
    ContinuousMap.const UnitTorus ((h.data.c-1:ℝ):ℂ)
  filter_upwards [h.exterior_match (y:=x) (ρ:=ρ) hk hr] with z hz f hf
  let a := h.deck 0 (restore W z.1)
  let b := h.deck 0 (restore W z.2)
  have he (y) (hy : R < dist y x) : (a 0 y).re = (b 0 y).re :=
    hz y 0 (by rw [add_zero];exact hy.le) 0 y (mem_closedBall_self le_rfl)
  have hh : torusMultiplication (V a) f = torusMultiplication (V b) f := by
    apply Lp.ext
    filter_upwards [hf,torusMultiplication_coe (V a) f,torusMultiplication_coe (V b) f]
      with y h₀ hu hv
    rw [hu,hv]
    rcases le_or_gt (dist y x) R with h₁|h₁
    · rw [h₀ h₁,mul_zero,mul_zero]
    · simp only [V,ContinuousMap.sub_apply,clampedPotential,ContinuousMap.coe_mk,he y h₁]
  rw [← h.restored_read,← h.restored_read]
  exact congrArg Neg.neg hh

variable {k n : ℕ}

theorem stage_exterior (hk : k ≤ s.grid.k) (hk₀ : 0 < k)
    (hr : ρ + m.padding φ h.data.i s.grid 0 < R)
    (d : ℕ → ℝ) (hd : ∀ i < k, h.hiddenRadius i ρ < d i)
    (hb : ∀ i < k, d i ≤ A^2*Real.sqrt (s.grid.t k))
    (hs : ∀ i < k, A^n*s.grid.t (i+1) < s.grid.t k → d i + Real.sqrt (s.grid.t (i+1))/10 ≤ R) :
    ∀ᵐ z ∂(lawB), h.Quiet k n x z.1 → h.Quiet k n x z.2 →
      Critical.Collar.Exterior ((h.stage k).A (restore W z.1)) ((h.stage k).A (restore W z.2)) x R := by
  filter_upwards [h.initial_exterior (x:=x) (hk₀.trans_le hk) hr,
    h.mask_equal_or_near hk x ρ d hd hb n] with z hz he h₁ h₂ u hu
  have ha (l) (hl : l ≤ k) :
      s.potentialAt l w z.1 (u:UV) = s.potentialAt l w z.2 (u:UV) := by
    induction l with
    | zero => exact hz _ hu
    | succ i ih =>
      rw [h.evolve,h.evolve,ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply,
        ih (Nat.le_of_succ_le hl)]
      rcases le_or_gt (s.grid.t k) (A^n*s.grid.t (i+1)) with ht|ht
      · rw [(he h₁ h₂ i hl).1 ht]
      · rw [update_exterior s i _ _ hu (hs i hl ht) (he h₁ h₂ i hl).2]
  rw [Sample.apply,Sample.apply,← h.potential,← h.potential,ha k le_rfl]

end Room
end Gauge
end Critical.Shield.Method.Vary
