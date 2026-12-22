import Critical.TransitArcAlong
import Critical.TransitArcStripReading
import Critical.TransitArcVelocity

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcLineFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open TwoLoop.Return LinearFlow

def massInput (w : Input) (c : ℝ) : Input := (w.1,(c,w.2.1.2),w.2.2)

def massVector : Input := (0,(1,0),0)

theorem massVector_norm : ‖massVector‖ = 1 := by
  simp [massVector,Prod.norm_def]

theorem massInput_add (w : Input) (t u : ℝ) :
    massInput w u = massInput w t + (u-t) • massVector := by
  simp [massInput,massVector,Prod.mk_add_mk,Prod.smul_mk,smul_eq_mul]

namespace Shot
variable (p : s.Shot y)
variable {v : Input} {ε E : ℝ}

variable (h : s.Room w)
local notation "c₀" => h.contact p.bound p.arc
local notation "t₀" => RealAxis.HeatSymbol.time (-y)
local notation "α₀" => Meter.refSum t₀ 0
variable {X : ℝ} (b : s.Account X) {k : Grid 4} {F : (ℕ → Ω) → ℝ}

theorem harmonic_mean_continuous (k : Grid 4) (hw : ∀ᶠ u in 𝓝 w, s.Room u) :
    ContinuousAt (fun x => ∫ z, p.harmonic k x z ∂ν₀) w := by
  obtain ⟨C,hC,h₁⟩ := p.harmonic_bound k
  obtain ⟨K,hK,h₂⟩ := p.harmonic_square k
  have hl : LipschitzOnWith ⟨Real.sqrt K,by positivity⟩
      (fun x => ∫ z, p.harmonic k x z ∂ν₀) {x | s.Room x} := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [Real.dist_eq]
    exact (Meter.scalar_moment_change (μ:=ν₀)
      (show 0 ≤ Real.sqrt K * dist x y by positivity)
      (p.harmonic_meas k x) (p.harmonic_meas k y) hC (h₁ x) (h₁ y)
      ((h₂ hx hy).trans_eq (by rw [mul_pow,Real.sq_sqrt hK]))).1
  exact hl.continuousOn.continuousAt hw

theorem harmonic_line {a b : ℝ} (hn : 0 < N) (hab : a ≤ b)
    (hw : ∀ t ∈ Icc a b, ∀ᶠ u in 𝓝 (massInput w t), s.Room u)
    (hr : ∀ t ∈ Ioo a b, Meter.LowRate ν₀ N (fun x k => p.harmonic k x)
      (massInput w t) massVector ε) (he : (b-a)*ε ≤ E) :
    Meter.LowChange ν₀ N (fun k => p.harmonic k (massInput w b))
      (fun k => p.harmonic k (massInput w a)) E := by
  have hc : Continuous (massInput w) := by unfold massInput; fun_prop
  refine Meter.low_along hn hab (massInput_add w) ?_ ?_ hr he
  · intro t ht
    exact (p.rawStrip_near N (hw t ht)).continuousAt.comp (hc.continuousAt)
  intro t ht k
  exact (p.harmonic_mean_continuous k (hw t ht)).comp hc.continuousAt

end Shot
end Gauge
end Critical.Shield.Method.Vary
