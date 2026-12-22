import PaperAlignment.CommonPowerPrefix

/-! Spatial localization for a pair of smoothed entries at any fixed width. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonPowerResampleTorusUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact
variable {b : Course (Space Ω) m} {n' t D η : ℝ} {y z : Contact (Space Ω) β}
  {u v : Space Ω → UnitTorusL2}



open RealAxis RealAxis.HeatSymbol MatrixSmoothing
namespace Comparison
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))
local notation "Pair" => UnitTorus × UnitTorus
variable {σ r γ A : ℝ} (hσ : 0 < σ) (hu : σ ≤ 1)

open Alarm.OffBall.Source Alarm.OffBall.Source.Arc
open Alarm.Mass.Force
variable {Ξ : Type} [MeasurableSpace Ξ]

open Stay.Source.EndpointKernel Cluster

local notation "Quad" => (UnitTorus × UnitTorus) × (UnitTorus × UnitTorus)
variable {L c w : ℝ} {K₀ : Tape j → Pair → ℂ}

open ProbabilityTheory

open Topology
variable {hσ : 0 < σ} {hu : σ ≤ 1} 

local instance commonPowerResampleTorusProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {μ : Measure Ξ} [IsProbabilityMeasure μ] {F H : Ξ → Pair → ℂ}
local notation "ν₄" => (Measure.prod ρ ρ)



def resample (F : Ξ → Pair → ℂ) (z : Ξ × Ξ) (u : Pair) :=
  F z.1 u - F z.2 u

theorem resample_mixed (h : Force.Mixed F C) : Force.Mixed (resample F) (C+C) := by
  refine ⟨?_,add_nonneg h.nonneg h.nonneg,fun z u =>
    (norm_sub_le _ _).trans (add_le_add (h.bound z.1 u) (h.bound z.2 u))⟩
  have ha := h.meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd :
    Measurable (fun z : (Ξ × Ξ) × Pair => (z.1.1,z.2)))
  have hb := h.meas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd :
    Measurable (fun z : (Ξ × Ξ) × Pair => (z.1.2,z.2)))
  exact ha.sub hb

theorem resample_integral (h : Force.Mixed F C) (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (p : Quad) :
    (∫ z, conj (resample F z p.1)*resample F z p.2 ∂μ.prod μ) = 2*covariance μ F p := by
  let f (z : Ξ) := conj (F z p.1)
  let g (z : Ξ) := F z p.2
  have hf : Integrable f μ := (h.section₁ p.1).conjugate.integrable
  have hg : Integrable g μ := (h.section₁ p.2).integrable
  have hm : Integrable (fun z => f z * g z) μ :=
    ((h.section₁ p.1).conjugate.product (h.section₁ p.2)).integrable
  have he (z : Ξ × Ξ) : conj (resample F z p.1)*resample F z p.2 =
      (f z.1*g z.1 + f z.2*g z.2) - (f z.1*g z.2 + g z.1*f z.2) := by
    unfold f g resample
    rw [map_sub]
    ring
  have h₁ : Integrable (fun z : Ξ × Ξ => f z.1*g z.1) (μ.prod μ) := by
    simpa using hm.mul_prod (integrable_const (μ := μ) (1:ℂ))
  have h₂ : Integrable (fun z : Ξ × Ξ => f z.2*g z.2) (μ.prod μ) := by
    simpa using (integrable_const (μ := μ) (1:ℂ)).mul_prod hm
  have h₃ : Integrable (fun z : Ξ × Ξ => f z.1*g z.2) (μ.prod μ) := hf.mul_prod hg
  have h₄ : Integrable (fun z : Ξ × Ξ => g z.1*f z.2) (μ.prod μ) := hg.mul_prod hf
  simp_rw [he]
  erw [integral_sub (h₁.add h₂) (h₃.add h₄),integral_add h₁ h₂,integral_add h₃ h₄,
    integral_prod _ h₁,integral_prod_symm _ h₂,integral_prod_mul f g,integral_prod_mul g f]
  simp only [integral_const,measureReal_univ_eq_one,one_smul,f,g,covariance]
  ring

end Comparison
end Critical.Shield.Reset
