import Critical.AnnulusSection
import Mathlib.Analysis.InnerProductSpace.Adjoint

noncomputable section
namespace Critical.Tangent
open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal
set_option maxHeartbeats 210000

variable {α X : Type} [MeasurableSpace α] [MeasurableSpace X]
    {μ : Measure α} {ρ : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]
    {Y B : α → ℝ} {G : α × X → ℝ}
local notation "γ" => μ.prod ρ

open scoped InnerProductSpace

namespace Turn
variable (r : Turn μ ρ)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (J : H →L[ℝ] Lp ℝ 2 (ρ.prod arc)) (D : α → H →L[ℝ] ℝ)

open Classical in
def vector (Y : α → ℝ) (a : α) : Lp ℝ 2 (ρ.prod arc) :=
  if h : MemLp (r.pull Y a) 2 (ρ.prod arc) then h.toLp _ else 0

def primitive (Y : α → ℝ) (a : α) := J.adjoint (r.vector Y a)

theorem section_mem (hY : Measurable Y) (hy : Integrable (fun p => Y p ^ 2) μ) :
    ∀ᵐ a ∂μ, MemLp (r.pull Y a) 2 (ρ.prod arc) := by
  filter_upwards [(r.pull_square hY hy).prod_right_ae] with a ha
  have hm : Measurable (r.pull Y a) :=
    (r.pull_meas hY).comp (measurable_const.prodMk measurable_id)
  exact (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr ha

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] in
theorem dual {a : α} (hy : MemLp (r.pull Y a) 2 (ρ.prod arc))
    (hD : ∀ᵐ p ∂ρ.prod arc, J ((D a).adjoint 1) p = G (a,p.1)) :
    D a (r.primitive J Y a) = ∫ p, r.pull Y a p * G (a,p.1) ∂ρ.prod arc := by
  have hh : D a (r.primitive J Y a) = ⟪D a (r.primitive J Y a), (1:ℝ)⟫_ℝ := by
    rw [RCLike.inner_apply',RCLike.conj_to_real,mul_one]
  rw [hh,← ContinuousLinearMap.adjoint_inner_right,primitive,
    ContinuousLinearMap.adjoint_inner_left,L2.inner_def,vector,dif_pos hy]
  apply integral_congr_ae
  filter_upwards [hD,hy.coeFn_toLp] with p hp hv
  rw [hp,hv,RCLike.inner_apply',RCLike.conj_to_real]

/-- Local primitive identity obtained by rotating a fresh independent
copy. The innovation is read using the Hilbert-space Gaussian map J. -/
theorem identity (h : r.Orbit B G) (hf : r.Fresh Y)
    (hY : Measurable Y) (hy : Integrable (fun p => Y p ^ 2) μ)
    (hc : (∫ a, Y a ∂μ) = 0) (hB : Measurable B) (hb : Integrable (fun p => B p ^ 2) μ)
    (hG : Measurable G) (hg : Integrable (fun p => G p ^ 2) γ)
    (hD : ∀ᵐ a ∂μ, ∀ᵐ p ∂ρ.prod arc, J ((D a).adjoint 1) p = G (a,p.1)) :
    Integrable (fun a => D a (r.primitive J Y a)) μ ∧
      (∫ a, D a (r.primitive J Y a) ∂μ) = ∫ a, Y a * B a ∂μ := by
  have he := ((r.section_mem hY hy).and hD).mono fun _ ha => r.dual J D ha.1 ha.2
  exact ⟨(r.pull_pair hY hy hG hg).integral_prod_left.congr
    (he.mono fun _ ha => ha.symm), (integral_congr_ae he).trans
      (r.pull_mehler h hf hY hy hc hB hb hG hg)⟩

end Turn
end Critical.Tangent
