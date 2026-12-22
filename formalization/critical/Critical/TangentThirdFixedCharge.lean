import Critical.TangentThirdFixedTape
import Critical.TangentThirdFixedLimit

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovFixedChargeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovFixedChargeTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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




open Outer.Start Outer.Modulation
open Tangent.Cubic (Price)
local notation "I" => Grid 4
local notation "e" => torusOperatorMode 1
variable {U F : ℝ}

theorem third_total (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hj : j < s.grid.k)
    (hy : y ∈ s.grid.arc j) (hA : 1 ≤ (⌊A⌋₊:ℝ))
    (hE : MeasurableSet E) (he : E ⊆ d.home.safe j)
    (ht : 0 < τ) (hp : (ν₀).real Eᶜ ≤ τ^2)
    (hc : m.cost s.grid ⌊A⌋₊ j ≤ L*σ)
    (h : Thin (Seed.product P) (d.home.readTape hj.le hy) (d.primary j)
      (d.velocity j E) σ K C κ J L ρ)
    (hu : d.home.data.i.ε^2 ≤ RealAxis.HeatSymbol.time (-y)) (hd : 2*max φ.radius 2 ≤ L)
    (hu' : 0 ≤ U) (hd' : 8 ≤ F) (hk : 0 ≤ κ) (hl : F ≤ L)
    (hr : Responsive (d.home.readTape hj.le hy) σ U F κ)
    (hM : 0 < M) (hb : Shot.FixedAllowance M U K C β κ J L ρ τ σ) :
    let b := d.home.contact hj.le hy
    ∃ χ : I → I → (ℕ → Ω) → ℂ,
      (∀ a k, InFourth (Seed.product P) (χ a k)) ∧
      (∀ a k, χ a k =ᵐ[ν₀] E.indicator
        (fun z => variation b (d.home.earlierJet j v z) z (e a) (e k))) ∧
      Price b.S (M^(-120:ℤ)) (assembled (Seed.product P) b.field χ) := by
  intro b
  have hs := h.frame.lower
  have hσ : Real.sqrt (RealAxis.HeatSymbol.time (-y)) = σ :=
    (congrArg Real.sqrt h.frame.time).trans (Real.sqrt_sq hs.le)
  have hh : 2*(max φ.radius 2 * Real.sqrt (RealAxis.HeatSymbol.time (-y))) ≤ L*σ := by
    rw [hσ,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hd hs.le
  have hL : 0 < L := by linarith only [h.radius]
  have hi := d.independent_three hj hy hu (mul_pos hL hs) hh
  have hc' {x x' f g} (ff : Probe σ x f) (gg : Probe σ x' g) := d.fixed_drive hw hj.le hy hA hE he ht.le hp hc h
    (by positivity : 0 < M^20) hb.velocity hb.short ff gg
  have ha {x x' f g} (ff : Probe σ x f) (gg : Probe σ x' g) := d.fixed_base hj.le hy h.frame hu' hd' hk hl hr
    (by positivity : 0 < M^20) hb.field hb.patch ff gg
  obtain ⟨hg,hf⟩ := fixed_read (V:=b.field) (a₀:=d.home.readTape hj.le hy)
    (o:=d.primary j) (T:=d.velocity j E)
    (by positivity : 0 < M^20) (priceRare_nn (κ:=κ) (L:=L) h.frame h.cost h.ext)
    ht hs h.upper hL hi (fun ff gg => ⟨hc' ff gg,h.moment ff gg⟩) (fun ff gg => ha ff gg)
  refine ⟨_,hg,fun a k => d.physical_eq hw hj.le hy hE he (e a) (e k),?_⟩
  have heq : b.S = σ^2 := h.frame.time
  rw [heq]
  exact hf.weaken hb.total

end Drive
end Gauge
end Critical.Shield.Method.Vary

