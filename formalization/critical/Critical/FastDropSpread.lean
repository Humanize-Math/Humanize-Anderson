import Critical.FastDropRemote

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Coordinates Topology Shield.Alarm.Mass
open scoped NNReal
set_option maxHeartbeats 320000

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {N K W δ D ξ A B s t : ℝ} {a : Kinetic} {X Y T U X' T' : Ω → ℝ}

open Seed Shield.Method.Vary ProbabilityTheory

namespace Drop
variable {ρ : ℝ} {d : GridDrop.Budget ρ} {p : Cover ρ}
  {F : Fin p.n → Ω → ℝ}

theorem Remote.scatter (h : Remote d p μ F)
    {Live : Fin p.n → Set Ω}
    (hm : ∀ l, MeasurableSet (Live l)) (ha : ∀ l, μ.real (Live l) ≤ d.J)
    (hn : ∀ i z, (∀ l ∈ neighborhood p i d.D, z ∉ Live l) → F i z = 0)
    (hy : ∀ z, Y z = ρ^2 * ∑ i, F i z) (hc : d.cost ≤ A^2) :
    Scatter μ Y (ρ^2*(p.n*d.K)) A := by
  have he (i) : (∫ z, (F i z)^2 ∂μ) ≤ d.second :=
    rare p i d.lower d.upper d.radius d.rare d.level hm ha (h.meas i) (h.bound i)
      (h.fourth i) (hn i)
  have hy₀ : Measurable Y := by
    rw [funext hy]
    exact measurable_const.mul (Finset.measurable_sum _ fun i _ => h.meas i)
  have hz (z) : |Y z| ≤ ρ^2*(p.n*d.K) := by
    rw [hy,abs_mul,abs_of_nonneg (sq_nonneg _)]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (sq_nonneg _)
    have h₁ : ∀ i ∈ Finset.univ, |F i z| ≤ d.K := fun i _ => h.bound i z
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
      Finset.sum_le_sum h₁
  have hY : MemLp Y 2 μ := MemLp.of_bound hy₀.aestronglyMeasurable _
    (.of_forall fun z => by rw [Real.norm_eq_abs]; exact hz z)
  refine ⟨hy₀,hz,∫ z, Y z ∂μ,?_⟩
  rw [← variance_eq_integral hy₀.aemeasurable,← cov_self hY,funext hy,
    cov_scale_left,cov_scale_right,finite_cov h.mem,← mul_assoc,← pow_add]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum
    (s := Finset.univ) (fun i _ => (h.row he i).trans hc)) (by norm_num; positivity)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,mul_comm (ρ^_)]
  exact mul_le_of_le_one_left (sq_nonneg _) (p.number d.lower d.upper)

end Drop
end Critical.LinearFlow.Meter

