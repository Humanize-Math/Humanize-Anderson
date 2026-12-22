import Critical.TangentSlotAvg
import Critical.AnnulusEvenSums

noncomputable section
namespace Critical.Tangent.Even.Pieces.Twin
open MeasureTheory ProbabilityTheory
open scoped ENNReal
set_option maxHeartbeats 320000

variable {α : Type} {m : MeasurableSpace α} [m₀ : MeasurableSpace α] [StandardBorelSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {p : ℕ} {X Y G : α → ℝ}
    {a b d c : ℝ}

theorem projected_readout (hm : m ≤ m₀) (hp : p ≠ 0)
    (hy : Y =ᵐ[μ] fun z => μ[G|m] z - ∫ u, G u ∂μ)
    (hx : Integrable X μ) (hg : Integrable G μ)
    (ha : Bound (law μ hm) p (fun v => X v.1-X v.2) a)
    (hb : Bound μ p (fun z => X z-c*G z) b) (hd : |∫ z, X z ∂μ| ≤ d) :
    Bound μ p (fun z => X z-c*Y z) (a+b+(d+b)) := by
  let V := fun z => X z-c*G z
  have he : |c * ∫ z, G z ∂μ| ≤ d+b := by
    have hu := hb.mean hp
    rw [Real.norm_eq_abs,integral_sub hx (hg.const_mul c),integral_const_mul] at hu
    simpa only [sub_sub_cancel] using (abs_sub _ _).trans (add_le_add hd hu)
  have h := ((residual ha hp hx).add (saved hb hp hm) hp).add
      (.constant (show ‖c * ∫ z, G z ∂μ‖ ≤ d+b by rwa [Real.norm_eq_abs])) hp
  have ht : (fun z => X z - μ[X|m] z + μ[V|m] z + c * ∫ u, G u ∂μ) =ᵐ[μ]
      fun z => X z - c*Y z := by
    filter_upwards [hy,condExp_sub hx (hg.const_mul c) m,condExp_smul c G m (μ:=μ)]
      with z hz hu hv
    change μ[V|m] z = μ[X|m] z - μ[fun u => c*G u|m] z at hu
    change μ[fun u => c*G u|m] z = c * μ[G|m] z at hv
    rw [hu,hv,hz]
    ring
  exact ⟨h.pos,h.measured.congr ht,(eLpNorm_congr_ae ht).symm.le.trans h.upper⟩

end Critical.Tangent.Even.Pieces.Twin
