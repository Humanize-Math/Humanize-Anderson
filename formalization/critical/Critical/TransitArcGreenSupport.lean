import Critical.AnnulusFreeBill
import Critical.AnnulusEvenExcess
import Critical.AnnulusEvenCore

noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory ProbabilityTheory Set Filter Even
open scoped ENNReal
set_option maxHeartbeats 240000
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a b B B₀ g N M : ℝ} {S : Set Ω}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Ω → E →L[ℝ] ℝ} {X P : Ω → E} {V : Ω → ℝ}

private theorem sensor_close (hn : 1 ≤ N) (hb : 0 ≤ B)
    {r p : ℝ} (h : g/N^10*p ≤ r) :
    g*B*p ≤ B*N^10*r := by
  have hn' := zero_lt_one.trans_le hn
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (show 0 ≤ B*N^10 by positivity))
  apply le_of_eq
  field_simp
  ring

theorem sensor_estimate (hg : 0 < g) (hn : 1 ≤ N) (hb : 0 ≤ B)
    (hS : MeasurableSet S) (hs : μ.real S ≤ Real.exp (-256*b))
    (hm : 0 ≤ M) (hF : Measurable fun z => F z (X z)) (hM : ∀ z, ‖F z‖ ≤ M)
    (hX : Bound μ 256 X a)
    (hV : Bill μ V (2*(g/N^10)*B₀))
    (h₁ : ∀ᵐ z ∂μ, g/N^10*‖P z‖ ≤ V z ∧
        (z ∉ S → |F z (X z - P z)| + g/N^10*‖P z‖ ≤ V z))
    (h₂ : ∀ᵐ z ∂μ, z ∉ S → |F z (P z)| ≤ g*B*‖P z‖) :
    Bound μ 128 (fun z => F z (X z))
      (2*(g/N^10+g*B)*B₀ + (M*a)*Real.exp (-b)) := by
  have hn' := zero_lt_one.trans_le hn
  have he := ((hX.weighted hm hF.aestronglyMeasurable
    (Eventually.of_forall fun z => (F z).le_of_opNorm_le (hM z) (X z))).short S hs).indicator hS
  have hL : 0 ≤ 1+B*N^10 := by positivity
  have hp := hV.scale (1+B*N^10)
  rw [abs_of_nonneg hL,show (1+B*N^10)*(2*(g/N^10)*B₀) =
    2*(g/N^10+g*B)*B₀ by field_simp; ring] at hp
  have hc : Bound μ 128 (fun z => (1+B*N^10)*V z) (2*(g/N^10+g*B)*B₀) :=
    ⟨hp.nn,hp.meas.aestronglyMeasurable,by simpa only [Nat.cast_ofNat] using hp.bound⟩
  refine (hc.add he.norm (by decide)).major hF.aestronglyMeasurable ?_
  filter_upwards [h₁,h₂] with z hz hq
  have hh : 0 ≤ g/N^10*‖P z‖ := by positivity
  have hv := hh.trans hz.1
  rw [Real.norm_eq_abs,Real.norm_eq_abs]
  refine le_trans ?_ (le_abs_self _)
  by_cases ht : z ∈ S
  · rw [indicator_of_mem ht, Real.norm_eq_abs]
    exact le_add_of_nonneg_left (mul_nonneg hL hv)
  rw [indicator_of_not_mem ht,norm_zero,add_zero,add_mul,one_mul]
  have hw : |F z (X z - P z)| ≤ V z := (le_add_of_nonneg_right hh).trans (hz.2 ht)
  refine le_trans ?_ (add_le_add hw ((hq ht).trans (sensor_close hn hb hz.1)))
  simpa only [map_sub,sub_add_cancel] using abs_add_le (F z (X z - P z)) (F z (P z))

end Critical.Tangent.FreeSum
