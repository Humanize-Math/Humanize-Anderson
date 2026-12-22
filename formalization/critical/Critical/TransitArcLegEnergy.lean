import Critical.TransitArcLegBox
import Critical.AnnulusEvenCore

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 260000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcLegEnergySeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2
local instance arcLegEnergyFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance arcLegEnergyProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩

open Shield Shield.Alarm Shield.Alarm.Mass Seed ProbabilityTheory
local notation "ν₁" => (volume : Measure UnitTorus)
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {t w A B K D κ R r : ℝ} {b : Seed.Cover w} {x y : UnitTorus} {u v : E₀}
  {M : Op}

open Tangent.Even Trajectory.FirstContact.Outer.Modulation
variable {Q : Ω → Op}
local notation "μ₀" => (P : Measure Ω)


variable {f : Ω → ℝ} {hr : 0 < r}

theorem split_energy (h : Energy P f A) (hk : 0 ≤ K) (hb : 0 ≤ B)
    (ha : A ≤ B*K) :
    ∃ Y : Ω → ℝ, Energy P Y K ∧ ∀ᵐ z ∂μ₀, f z ≤ B*Y z := by
  rcases hb.eq_or_lt with he|hb
  · subst B
    have hz : A = 0 := le_antisymm (by simpa using ha) h.pos
    have he : (∫ z, f z^2 ∂μ₀) = 0 :=
      le_antisymm (by simpa [hz] using h.bound) (integral_nonneg fun _ => sq_nonneg _)
    have h₀ := (integral_eq_zero_iff_of_nonneg (fun z => sq_nonneg (f z)) h.int).mp he
    refine ⟨fun _ => 0,⟨hk,fun _ => le_rfl,measurable_const,integrable_const _,by simp [sq_nonneg]⟩,?_⟩
    filter_upwards [h₀] with z h'
    change f z ^ 2 = 0 at h'
    rw [sq_eq_zero_iff.mp h',zero_mul]
  have hs := h.scale (C:=B⁻¹) (by positivity)
  have he : B⁻¹*A ≤ K := (inv_mul_le_iff₀ hb).mpr ha
  refine ⟨_,⟨hk,hs.nn,hs.meas,hs.int,hs.bound.trans (pow_le_pow_left₀ hs.pos he 2)⟩,?_⟩
  filter_upwards with z
  exact (mul_inv_cancel_left₀ hb.ne' (f z)).symm.le

theorem KernelMoments.split (h : KernelMoments P hr Q x y w 4 A)
    (hw : 0 < w) (ha : 0 ≤ A) (hk : 0 ≤ K) (hb : 0 ≤ B)
    (hs : (4*w)^4*A ≤ B*K) :
    ∃ Y : Ω → ℝ, Energy P Y K ∧
      ∀ᵐ z ∂μ₀, Real.sqrt (kernelPower x y w hr (Q z)) ≤ B*Y z := by
  have h₂ : KernelMoments P hr Q x y w 2 A := by
    refine ⟨h.1,?_⟩
    filter_upwards [h.2] with p hp
    exact hp.limit (by decide)
  exact split_energy (h₂.energy hw ha) hk hb hs

end Critical.LinearFlow.Meter
