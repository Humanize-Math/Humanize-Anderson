import Critical.AnnulusEvenBound


noncomputable section
namespace Critical.Tangent.Even
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal
set_option maxHeartbeats 175000

variable {α H G : Type*} [MeasurableSpace α] [NormedAddCommGroup H] [NormedAddCommGroup G]
  {μ : Measure α} {p : ℕ} {f : α → H} {g : α → G} {B C : ℝ}

namespace Bound

theorem zero : Bound μ p (fun _ => (0:H)) 0 :=
  ⟨le_rfl,aestronglyMeasurable_const, by simp⟩

theorem constant [IsProbabilityMeasure μ] {x : H} (h : ‖x‖ ≤ B) :
    Bound μ p (fun _ => x) B := by
  refine ⟨(norm_nonneg _).trans h,aestronglyMeasurable_const,?_⟩
  simpa only [measure_univ, ENNReal.one_rpow,one_mul,mul_one] using
    (eLpNorm_le_of_ae_bound (μ:=μ) (p:=p) (f:=fun _ => x) (.of_forall fun _ => h))

theorem sum {I : Type*} (hp : p ≠ 0) {T : I → α → H} {C : I → ℝ}
    (t : Finset I) (h : ∀ i ∈ t, Bound μ p (T i) (C i)) :
    Bound μ p (fun z => ∑ i ∈ t, T i z) (∑ i ∈ t, C i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (μ:=μ) (p:=p) (H:=H))
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj =>
      h j (Finset.mem_insert_of_mem hj)) hp

theorem uniform_sum {I : Type*} (hp : p ≠ 0) {T : I → α → H}
    (t : Finset I) (h : ∀ i ∈ t, Bound μ p (T i) B) :
    Bound μ p (fun z => ∑ i ∈ t, T i z) (t.card*B) := by
  simpa only [Finset.sum_const,nsmul_eq_mul] using
    sum (T:=T) (C:=fun _ => B) hp t h

theorem integral [IsFiniteMeasure μ] (h : Bound μ p f B) (hp : p ≠ 0) :
    Integrable f μ :=
  h.mem.integrable (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp)

theorem mean [IsProbabilityMeasure μ] [NormedSpace ℝ H] (h : Bound μ p f B) (hp : p ≠ 0) :
    ‖∫ z, f z ∂μ‖ ≤ B := by
  have hh := h.integral hp
  have hv := h.mem.integrable_norm_pow hp
  apply le_of_pow_le_pow_left₀ hp h.pos
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) p).trans
    (((convexOn_pow p).map_integral_le (continuous_id.pow p).continuousOn
      isClosed_Ici (.of_forall fun _ => norm_nonneg _) hh.norm hv).trans (h.moment hp))

theorem avg [IsFiniteMeasure μ] [NormedSpace ℝ H] {X : Type*} [MeasurableSpace X]
    {ρ : Measure X} [IsProbabilityMeasure ρ] {F : α × X → H}
    (h : Bound (μ.prod ρ) p F B) (hp : p ≠ 0) :
    Bound μ p (fun z => ∫ t, F (z,t) ∂ρ) B := by
  have hi := h.integral hp
  have he := h.mem.integrable_norm_pow hp
  have hm := h.measured.integral_prod_right'
  have hu : ∀ᵐ z ∂μ, ‖∫ t, F (z,t) ∂ρ‖^p ≤ ∫ t, ‖F (z,t)‖^p ∂ρ := by
    filter_upwards [hi.prod_right_ae,he.prod_right_ae] with z hz ht
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) p).trans ?_
    exact (convexOn_pow p).map_integral_le (continuous_id.pow p).continuousOn
      isClosed_Ici (.of_forall fun _ => norm_nonneg _) hz.norm ht
  have hu' := he.integral_prod_left.mono' (hm.norm.pow p)
    (hu.mono fun _ hz => by rw [Pi.pow_apply,Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) p)]; exact hz)
  exact of_moment hp h.pos hm hu' ((integral_mono_ae hu' he.integral_prod_left hu).trans
    ((integral_prod _ he).symm.le.trans (h.moment hp)))

theorem lift (h : Bound μ p f B)
    {X : Type*} [MeasurableSpace X] {ρ : Measure X} (t : X → α)
    (ht : MeasurePreserving t ρ μ) :
    Bound ρ p (fun x => f (t x)) B := by
  refine ⟨h.pos,h.measured.comp_quasiMeasurePreserving ht.quasiMeasurePreserving,?_⟩
  exact (eLpNorm_comp_measurePreserving h.measured ht).le.trans h.upper

end Bound
end Critical.Tangent.Even
