import Critical.OriginBeamRead

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovBeamModeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovBeamModeTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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



open scoped ComplexConjugate
open Room
namespace Shot



variable {X Y : Ω → ℝ} {F : Ω → ℂ}
local notation "μ" => (P : Measure Ω)

theorem modeCost.complex (h : Charged P F C) :
    modeCost P (fun z => (F z).re) C := by
  refine ⟨h.1.re,?_⟩
  have hh : SquareBound μ (Trajectory.centeredRead P F) C :=
    ⟨h.2.pos,h.2.energy.int,h.2.energy.bound⟩
  rw [show (∫ z, (F z).re ∂μ) = (∫ z, F z ∂μ).re from integral_re h.1]
  refine hh.measure (h.1.re.sub (integrable_const _)) ?_
  intro z
  rw [← Complex.sub_re,Real.norm_eq_abs]
  exact Complex.abs_re_le_norm _

theorem modeCost.relax (h : modeCost P X C) (hc : C ≤ M) :
    modeCost P X M := ⟨h.1,h.2.relax hc⟩

theorem modeCost.add (h : modeCost P X C) (k : modeCost P Y J) :
    modeCost P (fun z => X z+Y z) (C+J) := by
  refine ⟨h.1.add k.1,h.2.plus k.2 ((h.1.add k.1).sub (integrable_const _)) ?_⟩
  intro z
  simp only [Pi.sub_apply,Pi.add_apply,integral_add h.1 k.1]
  rw [add_sub_add_comm]
  exact norm_add_le _ _

theorem modeCost.sub (h : modeCost P X C) (k : modeCost P Y J) :
    modeCost P (fun z => X z-Y z) (C+J) := by
  refine ⟨h.1.sub k.1,h.2.plus k.2 ((h.1.sub k.1).sub (integrable_const _)) ?_⟩
  intro z
  simp only [Pi.sub_apply,integral_sub h.1 k.1]
  rw [sub_sub_sub_comm]
  exact norm_sub_le _ _

theorem modeCost.mul (h : modeCost P X C) (r : ℝ) :
    modeCost P (fun z => r*X z) (|r| * C) := by
  refine ⟨h.1.const_mul _,?_⟩
  simp_rw [integral_const_mul,← mul_sub]
  exact h.2.times r

theorem modeCost.const (P : ProbabilityMeasure Ω) (r : ℝ) :
    modeCost P (fun _ => r) 0 := by
  refine ⟨integrable_const _,le_rfl,?_,?_⟩ <;> simp

theorem modeCost.direct (hi : Integrable X μ) (hc : SquareBound μ X C) :
    modeCost P X (2*C) := by
  have hh : SquareBound μ (fun _ => (1:ℝ)) 1 := ⟨zero_le_one,integrable_const _,by simp⟩
  have hu := (hc.multiply hh hi (integrable_const _)).2
  simp only [mul_one] at hu
  have hz : SquareBound μ (fun _ => ∫ z,X z ∂μ) C := by
    simpa only [mul_one] using (hh.times (∫ z,X z ∂μ)).relax ((mul_one _).trans_le hu)
  rw [two_mul]
  exact ⟨hi,hc.plus hz (hi.sub (integrable_const _)) (fun _ => norm_sub_le _ _)⟩

theorem modeCost.outside {Z : Set Ω} (h : modeCost P X C)
    (hz : MeasurableSet Z) (hk : ∀ z, |X z| ≤ B)
    (hm : 0 ≤ M) (he : (μ).real Zᶜ*B^2 ≤ M^2) :
    modeCost P (Z.indicator X) (C+2*M) := by
  have hf : SquareBound μ (Zᶜ.indicator X) M := by
    have hg : Integrable (Zᶜ.indicator (fun _ => B^2)) μ :=
      (integrable_const _).indicator hz.compl
    have hh (z) : ‖Zᶜ.indicator X z‖^2 ≤ Zᶜ.indicator (fun _ => B^2) z := by
      by_cases h₀ : z ∈ Zᶜ
      · rw [indicator_of_mem h₀,indicator_of_mem h₀,Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hk z) 2
      · simp [indicator_of_not_mem h₀]
    have hi : Integrable (fun z => ‖Zᶜ.indicator X z‖^2) μ := by
      refine hg.mono' ((h.1.indicator hz.compl).norm.aestronglyMeasurable.pow 2)
        (.of_forall fun z => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hh z
    refine ⟨hm,hi,(integral_mono hi hg hh).trans ?_⟩
    rw [integral_indicator hz.compl,setIntegral_const,smul_eq_mul]
    exact he
  rw [show Z.indicator X = fun z => X z - Zᶜ.indicator X z by
    ext z; by_cases h' : z ∈ Z <;> simp [h']]
  exact h.sub (modeCost.direct (h.1.indicator hz.compl) hf)

end Shot
end Gauge
end Critical.Shield.Method.Vary

