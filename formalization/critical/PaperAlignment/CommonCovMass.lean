import PaperAlignment.CommonCovDifference

/-! Spatial localization for a pair of smoothed entries at any fixed width. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonCovMassTorusUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Decay Decay.MatrixLine Trajectory.FirstContact.Contact
open Alarm.OffBall.Collar
variable {Ξ : Type} [MeasurableSpace Ξ]

open Stay.Source.EndpointKernel Cluster

local notation "Quad" => (UnitTorus × UnitTorus) × (UnitTorus × UnitTorus)
variable {L c w : ℝ} {K₀ : Tape j → Pair → ℂ}

open ProbabilityTheory

open Topology
variable {hσ : 0 < σ} {hu : σ ≤ 1} 

local instance commonCovMassTorusProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {μ : Measure Ξ} [IsProbabilityMeasure μ] {F H : Ξ → Pair → ℂ}
local notation "ν₄" => (Measure.prod ρ ρ)

def overlap (F : Ξ → Pair → ℂ) (z : Ξ) (p : Quad) := conj (F z p.1)*F z p.2

theorem overlap_mixed (h : Force.Mixed F C) : Force.Mixed (overlap F) (C*C) := by
  refine ⟨?_,mul_nonneg h.nonneg h.nonneg,?_⟩
  · have hl := h.meas.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd) :
      Measurable (fun z : Ξ × Quad => (z.1,z.2.1)))
    have hr := h.meas.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd) :
      Measurable (fun z : Ξ × Quad => (z.1,z.2.2)))
    exact (Complex.continuous_conj.measurable.comp hl).mul hr
  intro z p
  rw [overlap,norm_mul,Complex.norm_conj]
  exact mul_le_mul (h.bound _ _) (h.bound _ _) (norm_nonneg _) h.nonneg

theorem mean_product (μ : Measure Ξ) [IsProbabilityMeasure μ] (h : Force.Mixed F C) :
    CBound (fun p : Quad => (∫ z, conj (F z p.1) ∂μ)*(∫ z, F z p.2 ∂μ)) (C*C) := by
  simp_rw [integral_conj]
  have hm := h.average μ
  refine ⟨(hm.conjugate.meas.comp measurable_fst).mul (hm.meas.comp measurable_snd),
    mul_nonneg h.nonneg h.nonneg,?_⟩
  intro p
  rw [norm_mul,Complex.norm_conj]
  exact mul_le_mul (hm.size _) (hm.size _) (norm_nonneg _) h.nonneg

theorem covariance_integrable (μ : Measure Ξ) [IsProbabilityMeasure μ] (h : Force.Mixed F C) :
    Integrable (covariance μ F) ν₄ :=
  ((overlap_mixed h).average μ).integrable.sub' (mean_product μ h).integrable

theorem average_entries {E : Type} [MeasurableSpace E] {ν : Measure E} [IsProbabilityMeasure ν]
    {F : Ξ → E → ℂ} (h : Force.Mixed F C) :
    (∫ z, (∫ p, F z p ∂ν) ∂μ) = ∫ p, (∫ z, F z p ∂μ) ∂ν := by
  have hh : CBound (fun _ : E => (1:ℂ)) 1 := ⟨measurable_const,zero_le_one,by simp⟩
  simpa only [Force.Mixed.against,one_mul] using h.unweighted (μ := μ) (ν := ν) hh

def mass (F : Ξ → Pair → ℂ) (z : Ξ) := ∫ p, F z p ∂ρ

theorem mass_mixed (h : Force.Mixed F C) : CBound (mass F) C := by
  have hh : CBound (fun _ : Pair => (1:ℂ)) 1 := ⟨measurable_const,zero_le_one,by simp⟩
  have he : Force.Mixed.against (fun _ : Pair => (1:ℂ)) F ρ = mass F := by
    funext w
    simp only [Force.Mixed.against,one_mul,mass]
  simpa only [he,one_mul] using h.contracted hh ρ

theorem covariance_formula (μ : Measure Ξ) [IsProbabilityMeasure μ] (h : Force.Mixed F C) :
    (∫ p, covariance μ F p ∂ν₄) =
      ∫ z, (↑(‖mass F z - (∫ w, mass F w ∂μ)‖^2):ℂ) ∂μ := by
  have h₀ (z : Ξ) :
      (∫ p, overlap F z p ∂ν₄) = conj (mass F z)*mass F z := by
    unfold overlap mass
    rw [integral_prod_mul (fun p => conj (F z p)) (F z),integral_conj]
  have h₁ := (average_entries (μ := μ) (ν := ν₄) (overlap_mixed h)).symm
  simp_rw [h₀] at h₁
  have h₂ : (∫ p : Quad, (∫ z, conj (F z p.1) ∂μ)*(∫ z, F z p.2 ∂μ) ∂ν₄) =
      (∫ z, conj (mass F z) ∂μ)*(∫ z, mass F z ∂μ) := by
    simp_rw [integral_conj]
    rw [integral_prod_mul (fun p => conj (∫ z, F z p ∂μ)) (fun p => (∫ z, F z p ∂μ)),
      integral_conj,← average_entries h]
    rfl
  change (∫ p, (∫ z, overlap F z p ∂μ) -
      (∫ z, conj (F z p.1) ∂μ)*(∫ z, F z p.2 ∂μ) ∂ν₄) = _
  rw [integral_sub ((overlap_mixed h).average μ).integrable (mean_product μ h).integrable,h₁,h₂]
  refine (HeatBudget.both_centered μ (mass_mixed h).conjugate (mass_mixed h)).symm.trans ?_
  simp_rw [integral_conj,← map_sub,Complex.conj_mul',Complex.ofReal_pow]

end Comparison
end Critical.Shield.Reset
