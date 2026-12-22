import Critical.TransitArcSpreadFar
import Critical.ModulationVector
import Critical.AlarmMassSlices

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance arcSpreadFourthSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}


open Trajectory.FirstContact.Outer.Modulation Trajectory.Body
variable {L : Coordinates.Kinetic} {k : I}

open TwoLoop.Return.Difference
variable {i j : Fin 4} {R T U : Op} {w C A B p q : ℝ} {e : E₀}

local notation "modShift" => Trajectory.FirstContact.Outer.Modulation.shift
local notation "mode" => torusOperatorMode 1

variable {μ : Measure Ω} {κ δ : ℝ}
open Trajectory.FirstContact.Outer.Residual


variable {P : Ω → Op} {H N : ℝ} {D : Ω → ℝ}

open Shield.Alarm.Mass ProbabilityTheory
variable [IsProbabilityMeasure μ] {G : Ω → Op} {X Y : Ω → ℝ}
  {σ ρ : ℝ}

open Seed Shield.Alarm
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
variable {b : Seed.Cover w} {F G₁ : Ω → E₀}

variable {G₂ F₁ : Ω → E₀} {D₀ : ℝ} {ν : ProbabilityMeasure Ω}
local notation "μ₀" => (ν : Measure Ω)

structure FourthLeg (ν : ProbabilityMeasure Ω) (F : Ω → E₀) (A : ℝ) : Prop where
  positive : 0 ≤ A
  meas : Measurable F
  energy : Energy ν (fun z => ‖F z‖^2) (A^2)

def weightedInner (p : ℝ) (F G : Ω → E₀) (z : Ω) := p*(⟪F z,G z⟫_ℂ).re

theorem FourthLeg.pair (hf : FourthLeg ν F A) (hg : FourthLeg ν G₁ B) (p : ℝ) :
    SpreadAt μ₀ (weightedInner p F G₁) (|p| *A*B) := by
  obtain ⟨hi,hh⟩ := hf.energy.cross hg.energy
  have hi' : Continuous (fun x : E₀ × E₀ => ⟪x.1,x.2⟫_ℂ) :=
    continuous_fst.inner continuous_snd
  have hc : Measurable (weightedInner p F G₁) := measurable_const.mul
    (Complex.continuous_re.measurable.comp (hi'.measurable.comp (hf.meas.prodMk hg.meas)))
  have hm : Integrable (fun z => p^2*(‖F z‖^2*‖G₁ z‖^2)) μ₀ := hi.const_mul _
  have hb (z) : (weightedInner p F G₁ z)^2 ≤ p^2*(‖F z‖^2*‖G₁ z‖^2) := by
    rw [weightedInner,mul_pow,← mul_pow ‖F z‖ ‖G₁ z‖]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_re_le_norm _).trans
      (norm_inner_le_norm _ _)) 2
  have hI : Integrable (fun z => (weightedInner p F G₁ z)^2) μ₀ :=
    hm.mono' (hc.pow_const 2).aestronglyMeasurable (.of_forall fun z => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hb z)
  have ha := hf.positive
  have hb' := hg.positive
  refine SpreadAt.of_square ((memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr hI)
    (by positivity) ((integral_mono hI hm hb).trans ?_)
  rw [integral_const_mul,mul_pow,mul_pow,sq_abs,mul_assoc]
  exact mul_le_mul_of_nonneg_left hh (sq_nonneg _)

theorem SpreadAt.add (h : SpreadAt μ X A) (k : SpreadAt μ Y B) :
    SpreadAt μ (X+Y) (A+B) := by
  have hx := h.mem
  have hy := k.mem
  refine ⟨hx.add hy,add_nonneg h.positive k.positive,?_⟩
  rw [← cov_self (hx.add hy),cov_sum hx hy (hx.add hy),
    cov_sum_right hx hy hx,cov_sum_right hx hy hy,cov_swap μ Y X,cov_self hx,cov_self hy]
  linarith only [h.bound,k.bound,(le_abs_self _).trans (h.covariance k)]

omit [IsProbabilityMeasure μ] in
theorem SpreadAt.increase (h : SpreadAt μ X A) (ha : A ≤ B) :
    SpreadAt μ X B :=
  ⟨h.mem,h.positive.trans ha,h.bound.trans (pow_le_pow_left₀ h.positive ha 2)⟩

end Critical.LinearFlow.Meter
