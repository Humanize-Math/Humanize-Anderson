import Critical.MeterPair
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The finite annulus motion and the average over grid offsets and
signed permutations. Different scales may be put into a disjoint sum
of the cell index sets. The support includes only active pairs. -/
noncomputable section
namespace Critical.Tangent
open Filter MeasureTheory ProbabilityTheory Set
set_option maxHeartbeats 260000
variable {Ω Γ I H : Type} [MeasurableSpace Ω] [MeasurableSpace Γ]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {μ : Measure Ω} {ρ : Measure Γ} [IsFiniteMeasure μ] [IsFiniteMeasure ρ]
    {B : Ω → ℝ} {D : Ω → H →L[ℝ] ℝ}

structure Motion (Ω Γ I H : Type) where
  active : Γ → Finset (I × I)
  weight : Γ → I → I → ℝ
  denom : Γ → I → ℝ
  h : Γ → I → H
  noise : Γ → I → Ω → ℝ
  localY : Γ → I → Ω → ℝ
  primitive : Γ → I → Ω → H

namespace Motion
variable (b : Motion Ω Γ I H)

def term (t : Γ) (p : I × I) (z : Ω) : H :=
  (-b.weight t p.1 p.2/b.denom t p.1) •
    (b.localY t p.1 z • b.h t p.2 - b.noise t p.2 z • b.primitive t p.1 z)

def raw (t : Γ) (z : Ω) := ∑ p ∈ b.active t, b.term t p z

def average (ρ : Measure Γ) (z : Ω) := ∫ t, b.raw t z ∂ρ

def Separated (μ : Measure Ω) (B : Ω → ℝ) (D : Ω → H →L[ℝ] ℝ)
    (t : Γ) (p : I × I) : Prop :=
  Nonempty (Slice μ B (b.localY t p.1) (b.noise t p.2)
    (fun z => D z (b.h t p.2)) (fun z => D z (b.primitive t p.1 z)))

structure Usable (μ : Measure Ω) (ρ : Measure Γ) (B : Ω → ℝ) (D : Ω → H →L[ℝ] ℝ) : Prop where
  pairs : ∀ᵐ t ∂ρ, ∀ p ∈ b.active t, b.Separated μ B D t p
  offsets : ∀ᵐ z ∂μ, Integrable (fun t => b.raw t z) ρ
  joint : Integrable (fun q : Ω × Γ => D q.1 (b.raw q.2 q.1)) (μ.prod ρ)

omit [MeasurableSpace Γ] [CompleteSpace H] [IsFiniteMeasure μ] in
theorem slot {t : Γ} {p : I × I} (h : b.Separated μ B D t p) :
    Integrable (fun z => D z (b.term t p z)) μ ∧ (∫ z, D z (b.term t p z) ∂μ) = 0 := by
  obtain ⟨s⟩ := h
  obtain ⟨hi,hz⟩ := s.joint
  simp only [term,map_smul,map_sub,smul_eq_mul]
  exact ⟨hi.const_mul _,by rw [integral_const_mul,hz,mul_zero]⟩

omit [MeasurableSpace Γ] [CompleteSpace H] [IsFiniteMeasure μ] in
theorem cancel {t : Γ} (h : ∀ p ∈ b.active t, b.Separated μ B D t p) :
    (∫ z, D z (b.raw t z) ∂μ) = 0 := by
  simp only [raw,map_sum]
  rw [integral_finset_sum _ (fun p hp => (b.slot (h p hp)).1)]
  exact Finset.sum_eq_zero fun p hp => (b.slot (h p hp)).2

theorem admissible (h : b.Usable μ ρ B D) :
    Integrable (fun z => D z (b.average ρ z)) μ ∧ (∫ z, D z (b.average ρ z) ∂μ) = 0 := by
  have he : (fun z => D z (b.average ρ z)) =ᵐ[μ] fun z => ∫ t, D z (b.raw t z) ∂ρ := by
    filter_upwards [h.offsets] with z hz
    exact ((D z).integral_comp_comm hz).symm
  refine ⟨h.joint.integral_prod_left.congr he.symm,?_⟩
  rw [integral_congr_ae he]
  change (∫ z, ∫ t, (fun q : Ω × Γ => D q.1 (b.raw q.2 q.1)) (z,t) ∂ρ ∂μ) = 0
  rw [← integral_prod _ h.joint,integral_prod_symm _ h.joint]
  exact integral_eq_zero_of_ae (h.pairs.mono fun t ht => b.cancel ht)

end Motion
end Critical.Tangent
