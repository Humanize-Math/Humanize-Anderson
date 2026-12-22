import Critical.OriginVelocityPatch

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovMeasureInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovMeasureTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

namespace Drive
variable (d : Drive s w v)




theorem price_total (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hj : j < s.grid.k)
    (hy : y ∈ s.grid.arc j) (hA : 1 ≤ (⌊A⌋₊:ℝ))
    (hE : MeasurableSet E) (he : E ⊆ d.home.safe j)
    (ht : 0 ≤ τ) (hp : (ν₀).real Eᶜ ≤ τ^2)
    (hc : m.cost s.grid ⌊A⌋₊ j ≤ L*σ)
    (h : Thin (Seed.product P) (d.home.readTape hj.le hy) (d.primary j)
      (d.velocity j E) σ K C κ J L ρ)
    (hu : d.home.data.i.ε^2 ≤ RealAxis.HeatSymbol.time (-y)) (hd : 2*max φ.radius 2 ≤ L) :
    let a := d.home.readTape hj.le hy
    let V := Outer.Residual.entry a (d.primary j) (d.velocity j E) unitVector unitVector
    (∫ z, ‖Trajectory.centeredRead (Seed.product P) V z‖^2 ∂ν₀) ≤
      variancePrice σ K C β κ J L ρ τ := by
  intro a V
  have hs := h.frame.lower
  have hσ : Real.sqrt (RealAxis.HeatSymbol.time (-y)) = σ :=
    (congrArg Real.sqrt h.frame.time).trans (Real.sqrt_sq hs.le)
  have hh : 2*(max φ.radius 2 * Real.sqrt (RealAxis.HeatSymbol.time (-y))) ≤ L*σ := by
    rw [hσ,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hd hs.le
  have hL : 0 < L := by linarith only [h.radius]
  apply h.variance ht
  intro i₁ i₂ i₃ i₄ f₁ f₂ f₃ f₄ h₁ h₂ h₃ h₄ hi hk hl
  have hv := d.independent hj hy hu i₁ i₃ (mul_pos hL hs) hh hl
  let Q := σ^2*magnitude J K β
  exact ⟨_,_,hv.comp (d.sketch_meas a i₁ i₂ (L*σ) Q f₁ f₂)
    (d.sketch_meas a i₃ i₄ (L*σ) Q f₃ f₄),
    d.price_shift hw hj.le hy hA hE he ht hp hc h h₁ h₂ hi,
    d.price_shift hw hj.le hy hA hE he ht hp hc h h₃ h₄ hk⟩

theorem physical_eq (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hj : j ≤ s.grid.k)
    (hy : y ∈ s.grid.arc j) (hE : MeasurableSet E) (he : E ⊆ d.home.safe j) (f g : H) :
    let a := d.home.readTape hj hy
    let b := d.home.contact hj hy
    Outer.Residual.entry a (d.primary j) (d.velocity j E) f g =ᵐ[ν₀]
      E.indicator (fun z => variation b (d.home.earlierJet j v z) z f g) := by
  intro a b
  filter_upwards [d.velocity_eq hw hj hE he] with z hz
  have hv : a.b.V (d.primary j z) = b.b.V z := by
    exact (d.home.play_current j z).trans (d.home.potential j z)
  have ha : a.T (d.primary j z) = b.T z := by
    ext1 u
    rw [a.screened_add,b.screened_add,hv]
    rfl
  have hi := a.inverse (d.primary j z)
  rw [ha] at hi
  have hh (f : H) : state a (d.primary j z) f = state b z f := by
    rw [state,state,hv,hi.unique (b.inverse z)]
  by_cases h : z ∈ E
  · rw [Outer.Residual.entry,hz,indicator_of_mem h,indicator_of_mem h,variation,variation,hh,hh]
  · rw [Outer.Residual.entry,hz,indicator_of_not_mem h,indicator_of_not_mem h,variation,
      ContinuousLinearMap.zero_apply,inner_zero_right]

end Drive
end Gauge
end Critical.Shield.Method.Vary

