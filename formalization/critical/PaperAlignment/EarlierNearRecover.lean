import PaperAlignment.EarlierNearException
import PaperAlignment.CrudeTwin

/-! Recovering a measurable local approximation without dividing by the conditional safe mass. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 640000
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
open Tangent.Match Even
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {k p : ℕ} {t H c : ℝ} {X : TangentV}


open Shot Even.Pieces Room
local notation "rad" => Tangent.Radii.radius N A θ



open Alarm.OffBall



variable {i l : ℕ}

variable {K₀ : ℝ}



variable {α : Type} {I : MeasurableSpace α} [m₀ : MeasurableSpace α] [StandardBorelSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {hm : I ≤ m₀}
    {E S : Set α} {D : ℝ} {Z : α → ℂ}

theorem earlier_near_recover (hA : 1 ≤ A) (hH : 0 ≤ H) (hK : 6*(K₀+2) ≤ historyExponent m)
    (hE : MeasurableSet E) (hS : MeasurableSet S)
    (hp : μ.real E ≤ 2*Real.exp (-256*(2*(frozenExponent q m.H K*A))))
    (hZ : Capped μ 256 Z (2*(Real.exp ((historyExponent m+56)*A)*H)))
    (hz : AEStronglyMeasurable Z (μ.restrict S))
    (h : ∃ U : α → ℝ, Bound μ 128 U D ∧ ∀ᵐ z ∂Twin.law μ hm,
      z.1 ∈ S ∩ Eᶜ → z.2 ∈ S ∩ Eᶜ → ‖Z z.1 - Z z.2‖ ≤ U z.1 + U z.2) :
    ∃ Y : α → ℂ, Measurable[I] Y ∧ Bound (μ.restrict S) 128 (fun z => Z z - Y z)
      (2*(D+6*(Real.exp (-K₀*A)*H))) := by
  obtain ⟨U,hU,hu⟩ := h
  rcases hH.eq_or_lt with hh | hh
  · subst H
    obtain ⟨V,hV,hv⟩ := hZ
    refine ⟨fun _ => 0,measurable_const,?_⟩
    simp only [sub_zero,mul_zero,add_zero] at hV ⊢
    refine (((hV.limit (by decide : 128 ≤ 256)).mono_measure Measure.restrict_le_self).major
      hz ?_).mono (mul_nonneg (by norm_num) hU.pos)
    exact (ae_restrict_of_ae hv).mono fun _ hv => hv.trans (le_abs_self _)
  obtain ⟨V,hV,hv,t,ht⟩ := earlier_exception_budget hA hh hK hE hp hZ
  let W z := ‖U z‖ + V z
  have hw : Bound μ 128 W _ := hU.norm.add hV (by decide)
  have he : ∀ᵐ z ∂Twin.law μ hm, z.1 ∈ S → z.2 ∈ S →
      ‖Z z.1 - Z z.2‖ ≤ W z.1 + W z.2 := by
    filter_upwards [hu,(Twin.first μ hm).quasiMeasurePreserving.ae ht,
      (Twin.second μ hm).quasiMeasurePreserving.ae ht] with z hq ha hb hs hs'
    unfold W
    by_cases h₁ : z.1 ∈ E
    · exact (norm_sub_le _ _).trans (by linarith only [ha.2 h₁,hb.1,norm_nonneg (U z.1),norm_nonneg (U z.2)])
    by_cases h₂ : z.2 ∈ E
    · exact (norm_sub_le _ _).trans (by linarith only [hb.2 h₂,ha.1,norm_nonneg (U z.1),norm_nonneg (U z.2)])
    apply (hq ⟨hs,h₁⟩ ⟨hs',h₂⟩).trans
    exact add_le_add ((le_abs_self _).trans (le_add_of_nonneg_right (hv _)))
      ((le_abs_self _).trans (le_add_of_nonneg_right (hv _)))
  obtain ⟨Y,hY,hy⟩ := Twin.complex_interval hS hz hw.measured he
  refine ⟨Y,hY,?_⟩
  have hmy := (hY.mono hm le_rfl).aestronglyMeasurable (μ:=μ.restrict S)
  refine (hw.mono_measure Measure.restrict_le_self).weighted (by norm_num : (0:ℝ) ≤ 2)
    (hz.sub hmy) ?_
  filter_upwards [(ae_restrict_iff' hS).mpr hy] with z h'
  exact h'.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))

end Board
end Gauge
end Critical.Shield.Method.Vary