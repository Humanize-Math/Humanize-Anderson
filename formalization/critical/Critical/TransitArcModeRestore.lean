import Critical.AnnulusRateMeasure
import Critical.TransitArcModeGap
import Critical.TransitArcHarmonics
import Critical.ResetChargeLimit

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcModeRestoreFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 330000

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

variable (h : s.Room w)

private theorem inverse_of_potential {Z Z' : Type} [MeasurableSpace Z] [MeasurableSpace Z']
    (a : Contact Z β) (b : Contact Z' β) (x : Z) (y : Z')
    (hs : a.s = b.s) (ha : a.a = b.a) (hv : a.b.V x = b.b.V y)
    (hn : Screen.Near b.a β) (hu : β ≤ 1) :
    a.fixedG x = b.fixedG y := by
  have he : a.fixedOp x = b.fixedOp y := by
    ext f : 1
    rw [Contact.fixedOp,Contact.fixedOp,hs,RealAxis.HeatSymbol.screened_apply,
      RealAxis.HeatSymbol.screened_apply,Sample.A,Sample.A]
    simp only [LinearMap.add_apply,LinearMap.comp_apply,ContinuousLinearMap.coe_coe,
      a.principal,b.principal,ha,hv]
  have hi := (a.fixed_spec (ha.symm ▸ hn) hu x).1
  rw [he] at hi
  exact hi.unique (b.fixed_spec hn hu y).1

theorem fixed_distribution (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j) (ha : A ≤ -w.1)
    {a : Contact (Space Ω) β}
    (hs : Reset.Solution (s.rolling (-w.1) w.2.1) j y a) :
    IdentDistrib (h.contact hj hy).fixedG a.fixedG ν₀ (supply P) := by
  rw [← s.fixed_rolling ha] at hs
  let d := h.readTape hj hy
  have hn : Screen.Near d.a β := h.near
  have he : a.fixedG = d.fixedG ∘ h.deck j := by
    funext z
    refine inverse_of_potential a d _ _ ?_ hs.symbol ?_ hn q.short
    · change a.s = -y
      linarith only [hs.time]
    · rw [hs.phase]
      exact (h.play_potential j z).symm
  have hf : (h.contact hj hy).fixedG = d.fixedG ∘ (h.deck j ∘ restore W) := by
    funext z
    exact inverse_of_potential _ _ _ _ rfl rfl
      (h.play_potential j (restore W z)).symm hn q.short
  have hd := h.deck_measurable j
  have hl : IdentDistrib (h.deck j ∘ restore W) (h.deck j) ν₀ (supply P) :=
    ⟨(hd.comp (restore_measurable W)).aemeasurable,hd.aemeasurable,
      m.restore_law W φ h.data.i s.grid j⟩
  rw [he,hf]
  exact hl.comp (d.fixed_measurable hn q.short)

end Room

open LinearFlow
local notation "t₀" => RealAxis.HeatSymbol.time (-y)
local notation "e" => torusOperatorMode 1
local notation "α₀" => Meter.refSum t₀ 0

theorem Shot.harmonic_law (p : s.Shot y) (h : s.Room w) (ha : A ≤ -w.1)
    {a : Contact (Space Ω) β}
    (hs : Reset.Solution (s.rolling (-w.1) w.2.1) (s.grid.firstFace y) y a)
    (k : Grid 4) :
    IdentDistrib (p.harmonic k w) (Reset.modeValue a (e k) (α₀ k)) ν₀ (supply P) := by
  have hm : Measurable (Meter.diagonal (e k) (α₀ k)) := by
    have hu := Complex.continuous_re.measurable.comp
      ((innerSL ℂ (e k)).measurable.comp
        ((show Measurable (fun R : UnitTorusOperator => R) from measurable_id).apply_continuousLinearMap (e k)))
    exact (measurable_const.mul hu).sub measurable_const
  rw [funext (p.harmonic_eq k h)]
  exact (h.fixed_distribution p.bound p.arc ha hs).comp hm

end Gauge
end Critical.Shield.Method.Vary
