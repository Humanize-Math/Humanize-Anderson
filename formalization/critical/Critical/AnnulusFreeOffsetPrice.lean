import Critical.AnnulusFreeRecall
import Critical.AnnulusEvenCore

noncomputable section
namespace Critical.Tangent.Even.Pieces.Twin
open MeasureTheory ProbabilityTheory
open scoped ENNReal
set_option maxHeartbeats 320000

variable {α : Type} {m : MeasurableSpace α} [m₀ : MeasurableSpace α] [StandardBorelSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {p : ℕ} {X Y G : α → ℝ}
    {a b d c : ℝ}

theorem centered_residual (hm : m ≤ m₀) (hp : p ≠ 0) (hc : 0 < c)
    (hy : Y =ᵐ[μ] fun z => μ[G|m] z - ∫ u, G u ∂μ)
    (hx : Integrable X μ) (hz : (∫ z, X z ∂μ) = 0) (hg : Integrable G μ)
    (ha : Bound (law μ hm) p (fun v => X v.1-X v.2) a)
    (hb : Bound μ p (fun z => X z-c*G z-d) b) :
    Bound μ p (fun z => X z-c*Y z) (a+b+b) := by
  let V := fun z => G z + d/c
  have he : Y =ᵐ[μ] fun z => μ[V|m] z - ∫ u, V u ∂μ := by
    filter_upwards [hy,condExp_add hg (integrable_const (d/c)) m] with z h₁ h₂
    change μ[V|m] z = μ[G|m] z + μ[fun _ => d/c|m] z at h₂
    rw [h₂,condExp_const hm,h₁]
    unfold V
    rw [integral_add hg (integrable_const _),integral_const,
      Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
    ring
  have hh : Bound μ p (fun z => X z - c*V z) b := by
    simp only [V,mul_add,mul_div_cancel₀ _ hc.ne',← sub_sub]
    exact hb
  have h := projected_readout hm hp he hx (hg.add (integrable_const _)) ha hh
    (by rw [hz,abs_zero] : |∫ z, X z ∂μ| ≤ 0)
  rw [zero_add] at h
  exact h

theorem centered_refresh (hm : m ≤ m₀) (hp : p ≠ 0) (hc : 0 < c)
    (hy : Y =ᵐ[μ] fun z => μ[G|m] z - ∫ u, G u ∂μ)
    (hx : Integrable X μ) (hz : (∫ z, X z ∂μ) = 0) (hg : Integrable G μ)
    (ha : Bound (law μ hm) p (fun v => X v.1-X v.2) a)
    {S : Set α} (hs : MeasurableSet S)
    (he : ∀ᵐ z ∂μ, z ∉ S → X z-c*G z = d)
    (hb : Bound (μ.restrict S) p (fun z => X z-c*G z-d) b) :
    Bound μ p (fun z => X z-c*Y z) (a+b+b) := by
  apply centered_residual hm hp hc hy hx hz hg ha (d:=d)
  have he' : S.indicator (fun z => X z-c*G z-d) =ᵐ[μ] fun z => X z-c*G z-d := by
    filter_upwards [he] with z h
    by_cases hz' : z ∈ S
    · exact Set.indicator_of_mem hz' _
    · rw [Set.indicator_of_not_mem hz',h hz',sub_self]
  have h := hb.indicator hs
  exact ⟨h.pos,h.measured.congr he',(eLpNorm_congr_ae he').symm.le.trans h.upper⟩

end Critical.Tangent.Even.Pieces.Twin
