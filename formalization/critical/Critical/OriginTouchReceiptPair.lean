import Critical.OriginTouchReceipt

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovBeamTouchReceiptPairFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovBeamTouchReceiptPairTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}

open TwoLoop.Return
local notation "I" => PAM4D.Grid 4


variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) {δ : ℝ} (y : Contact Ω δ)
  {v a b d t p c γ : ℝ}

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
variable {j : ℕ} {R V J : ℝ} {x x' : UnitTorus} {T₀ : Ω → Tape j}



variable {S₁ S₂ : Tape j → Op}


open Shield.Method.Vary.Gauge.Shot

namespace Touch
open scoped ENNReal
variable (ψ : UnitTorusMollifier) {l s K : ℝ} {Λ : Ω → ℝ} 

open Tangent.Origin
variable {U₀ : Ω → ℝ} {D₀ : Ω → ℂ}

theorem Receipt.velocity (h : Receipt P s A (fun z => D₀ z - (U₀ z:ℂ)))
    (hi : Integrable U₀ μ) (hc : ∫ z,U₀ z ∂μ = 0)
    (hd : Integrable D₀ μ) (hk : RMS P (centeredRead P D₀) B) :
    SquareBound μ U₀ (A+B) := by
  refine h.centered.plus (show SquareBound μ (centeredRead P D₀) B from
    ⟨hk.pos,hk.energy.int,hk.energy.bound⟩) hi ?_
  intro z
  have he : (U₀ z:ℂ) =
      centeredRead P D₀ z - centeredRead P (fun z => D₀ z - (U₀ z:ℂ)) z := by
    rw [centeredRead,centeredRead,integral_sub hd (show Integrable (fun z => (U₀ z:ℂ)) μ from hi.ofReal),integral_complex_ofReal,hc,
      Complex.ofReal_zero,sub_zero]
    abel
  rw [← Complex.norm_real,he,add_comm]
  exact norm_sub_le _ _

theorem Receipt.amount (h : Receipt P s A X) {r : ℝ} (hf : ∀ z,
    F z-G z-((r*U₀ z:ℝ):ℂ) = (r:ℂ)*X z) :
    s*(∫ z, ‖((r*U₀ z:ℝ):ℂ)-(F z-G z)‖ ∂μ) ≤ |r| * A := by
  have he (z) : ‖((r*U₀ z:ℝ):ℂ)-(F z-G z)‖ = |r| * ‖X z‖ := by
    rw [norm_sub_rev,hf,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  simp_rw [he]
  rw [integral_const_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left h.first (abs_nonneg _)

theorem Receipt.difference (h : Receipt P s A X) {r : ℝ} (hf : ∀ z,
    F z-G z-((r*U₀ z:ℝ):ℂ) = (r:ℂ)*X z)
    (hi : Integrable U₀ μ) (hc : ∫ z,U₀ z ∂μ = 0)
    (hF : Integrable F μ) (hG : Integrable G μ) :
    SquareBound μ (fun z => Tangent.Origin.deviation r (U₀ z) (centeredRead P G z) (centeredRead P F z))
      (|r| * A) := by
  have he : (∫ z, F z ∂μ) - (∫ z, G z ∂μ) = (r:ℂ)*∫ z, X z ∂μ := by
    have hh := integral_congr_ae (show (fun z => F z-G z-((r*U₀ z:ℝ):ℂ)) =ᵐ[μ]
      fun z => (r:ℂ)*X z from .of_forall hf)
    simp only [Complex.ofReal_mul] at hh
    have hk : Integrable (fun z => F z-G z) μ := hF.sub hG
    rw [integral_sub hk (show Integrable (fun z => (r:ℂ)*(U₀ z:ℂ)) μ from hi.ofReal.const_mul _),integral_sub hF hG,
      integral_const_mul,integral_complex_ofReal,hc,Complex.ofReal_zero,mul_zero,
      sub_zero,integral_const_mul] at hh
    exact hh
  have h₀ (z) : ‖Tangent.Origin.deviation r (U₀ z) (centeredRead P G z) (centeredRead P F z)‖ =
      |r| * ‖centeredRead P X z‖ := by
    have hh : Tangent.Origin.deviation r (U₀ z) (centeredRead P G z) (centeredRead P F z) =
        (r:ℂ) * centeredRead P X z := by
      rw [Tangent.Origin.deviation,centeredRead,centeredRead,centeredRead,mul_sub,← hf,← he]
      abel
    rw [hh,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  refine ⟨mul_nonneg (abs_nonneg _) h.centered.pos,?_,?_⟩
  · simp_rw [h₀,mul_pow]
    exact h.centered.int.const_mul _
  simp_rw [h₀,mul_pow]
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left h.centered.bound (sq_nonneg _)
end Touch

end Residual
end Critical.Trajectory.FirstContact.Outer

