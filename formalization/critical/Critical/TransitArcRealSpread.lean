import Critical.OriginReadRate
import Critical.TransitArcFirstError

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance prefixEntrySpreadFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance prefixEntrySpreadTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 530000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {f g : H} {A B C D r : ℝ} {X : Ω → ℂ}

open TwoLoop.Return
open Ward Modulation
local notation "ν" => (volume : Measure UnitTorus)
variable {U : Ω → H} {T : Ω → Op}

namespace Residual
open Born Shield.Alarm ProbabilityTheory

open Trajectory (centeredRead)
variable {F G Z : Ω → ℂ}

open Mass
variable {w M₀ E κ L : ℝ} {p₀ : Seed.Cover w}

open Shield.Method
variable {j : ℕ} {R : ℝ} {a₀ b₀ : UnitTorus} {T₀ : Ω → Tape j}
open Shield.Method.Vary.Gauge

variable {N : ℝ} {Z₀ : Fin p₀.n → Fin p₀.n → Ω → ℂ} {Y : Ω → ℝ}

theorem Separated.real_spread (h : Separated P p₀ Z₀ M₀ E D κ) (hl : 32*D ≤ L)
    (he : E*Real.exp (-(κ/64)*L) ≤ M₀)
    (hx : ∀ z, X z = ∑ i, ∑ j, Z₀ i j z) (hy : ∀ᵐ z ∂μ, Y z = (X z).re)
    (hv : 12*M₀^2*row L κ ^ 3 ≤ (C/N)^2/4) :
    firstSpread μ Y C N := by
  have hh : MemLp X 2 μ := by
    rw [show X = fun z => ∑ i, ∑ j, Z₀ i j z from funext hx]
    refine memLp_finset_sum _ (f:=fun i z => ∑ j, Z₀ i j z) fun i _ =>
      memLp_finset_sum _ (f:=Z₀ i) fun j _ => ?_
    exact (memLp_two_iff_integrable_sq_norm (h.moment i j).meas.aestronglyMeasurable).mpr
      (h.moment i j).energy.int
  let c := ∫ z, X z ∂μ
  have ht : MemLp (centeredRead P X) 2 μ := hh.sub (memLp_const c)
  have hi := (memLp_two_iff_integrable_sq_norm ht.aestronglyMeasurable).mp ht
  have h₀ : (fun z => (Y z-c.re)^2) =ᵐ[μ] fun z => ((centeredRead P X z).re)^2 := by
    filter_upwards [hy] with z hz
    simp only [hz,centeredRead,Complex.sub_re,c]
  have hm : AEStronglyMeasurable (fun z => (Y z-c.re)^2) μ :=
    (((Complex.continuous_re.comp_aestronglyMeasurable ht.aestronglyMeasurable).pow 2).congr h₀.symm)
  have hb : ∀ᵐ z ∂μ, (Y z-c.re)^2 ≤ ‖centeredRead P X z‖^2 := by
    filter_upwards [h₀] with z hz
    rw [hz,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) _
  have hi' : Integrable (fun z => (Y z-c.re)^2) μ := hi.mono' hm (by
    filter_upwards [hb] with z hz
    rwa [Real.norm_of_nonneg (sq_nonneg _)])
  exact ⟨c.re,hi',(integral_mono_ae hi' hi hb).trans ((h.total hl he hx).trans hv)⟩

end Residual
end Critical.Trajectory.FirstContact.Outer
