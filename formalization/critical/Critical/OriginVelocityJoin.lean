import Critical.OriginVelocityExcess

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovJoinInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovJoinTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge



local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {v : Input} {σ ρ κ τ : ℝ}




open Outer.Residual
variable {E : Set (ℕ → Ω)} {x x' : UnitTorus} {f g : H}



namespace Shot
variable {U V X Y : Ω → ℂ}
local notation "μ" => (P : Measure Ω)

theorem adjoin_centered (hu : Measurable U) (hv : Measurable V)
    (hx : U =ᵐ[μ] X) (hy : V =ᵐ[μ] Y)
    (hX : SquareBound μ (Trajectory.centeredRead P X) C)
    (hd : 0 ≤ M) (hY : Paid P (fun z => ‖Y z-X z‖^2) (M^2)) :
    SquareBound μ (Trajectory.centeredRead P Y) (C+2*M) := by
  have hh {F G : Ω → ℂ} (he : F =ᵐ[μ] G) :
      (fun z => ‖Trajectory.centeredRead P F z‖^2) =ᵐ[μ] (fun z => ‖Trajectory.centeredRead P G z‖^2) := by
    filter_upwards [he] with z hz
    rw [Trajectory.centeredRead,Trajectory.centeredRead,hz,integral_congr_ae he]
  have hm : Measurable (Trajectory.centeredRead P U) := hu.sub measurable_const
  have h₀ : RMS P (Trajectory.centeredRead P U) C := by
    refine ⟨hm,hX.pos,fun _ => norm_nonneg _,hm.norm,hX.int.congr (hh hx).symm,?_⟩
    rw [integral_congr_ae (hh hx)]
    exact hX.bound
  have h₁ : RMS P (fun z => V z-U z) M := by
    obtain ⟨T,hi,ht,hb⟩ := hY
    have hc : ∀ᵐ z ∂μ, ‖V z-U z‖^2 ≤ T z := by
      filter_upwards [hx,hy,hb] with z hz hz' hf
      rw [hz,hz']
      exact (le_abs_self _).trans hf
    have hd' : Integrable (fun z => ‖V z-U z‖^2) μ := hi.mono'
      ((hv.sub hu).norm.pow_const 2).aestronglyMeasurable (by
        filter_upwards [hc] with z hz
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hz)
    exact ⟨hv.sub hu,hd,fun _ => norm_nonneg _,(hv.sub hu).norm,hd',
      (integral_mono_ae hd' hi hc).trans ht⟩
  have h₂ : RMS P (Trajectory.centeredRead P V) (C+2*M) := by
    have h₃ : Integrable U μ := by
      exact (h₀.int.add (integrable_const (∫ z, U z ∂μ))).congr
        (.of_forall fun z => sub_add_cancel _ _)
    have h₄ : Integrable V μ := by
      exact (h₁.int.add h₃).congr (.of_forall fun z => sub_add_cancel _ _)
    have he : Trajectory.centeredRead P V =
        fun z => Trajectory.centeredRead P U z + Trajectory.centeredRead P (fun u => V u-U u) z := by
      ext1 z
      unfold Trajectory.centeredRead
      rw [integral_sub h₄ h₃]
      ring
    rw [he]
    exact h₀.add h₁.center
  refine ⟨h₂.pos,h₂.energy.int.congr (hh hy),?_⟩
  rw [← integral_congr_ae (hh hy)]
  exact h₂.energy.bound

end Shot
end Gauge
end Critical.Shield.Method.Vary

