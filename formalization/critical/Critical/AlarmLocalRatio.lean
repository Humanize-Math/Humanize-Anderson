import Critical.AlarmLocalSign
import FixedMass.RareMarkedLocalEnergy

/-! Local positivity and a local norm bound identify a source term as
a nonnegative bounded multiple of the solution, even on its zero set. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Filter Metric
open scoped ENNReal NNReal FixedMass InnerProductSpace Topology
set_option maxHeartbeats 960000


namespace Lens
variable (b : Lens)

def act : EuclideanRealL2 →L[ℝ] EuclideanRealL2 :=
  rareEuclideanCutoffMultiplication b.cut b.continuous.measurable
    (fun x => (b.range x).1) (fun x => (b.range x).2)

theorem action (u : EuclideanRealL2) :
    ⇑(b.act u) =ᵐ[volume] fun x => b.cut x*u x :=
  rareEuclideanCutoffMultiplication_coe _ _ _ _ _

theorem inner (u v : EuclideanRealL2) :
    ⟪b.act (b.act u),v⟫_ℝ = ∫ x, b.cut x^2 * (u x * v x) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [b.action (b.act u),b.action u] with x hx hy
  rw [hx,hy,RCLike.inner_apply',RCLike.conj_to_real]
  ring

theorem inner_norm (u : EuclideanRealL2) :
    ⟪b.act (b.act u),u⟫_ℝ = ‖b.act u‖^2 := by
  rw [b.inner,← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [b.action u] with x hx
  rw [hx,RCLike.inner_apply',RCLike.conj_to_real]
  ring

theorem energy (u : EuclideanRealL2) :
    (∫ x, b.cut x^2 * (u x)^2) = ‖b.act u‖^2 := by
  rw [← b.inner_norm,b.inner]
  simp only [sq]

theorem integrable_energy (u : EuclideanRealL2) :
    Integrable (fun x => b.cut x^2 * (u x)^2) := by
  refine ((Lp.memLp (b.act u)).integrable_sq).congr ?_
  filter_upwards [b.action u] with x hx
  simp only [hx,mul_pow]

end Lens

structure LocalOrder (u z : EuclideanRealL2) (C : ℝ) : Prop where
  nonnegative : 0 ≤ C
  positive : ∀ b : Lens, 0 ≤ ⟪b.act (b.act u),z⟫_ℝ
  pairing : ∀ (b : Lens) (k : EuclideanRealL2),
    ⟪b.act (b.act k),z⟫_ℝ ≤ C*‖b.act k‖*‖b.act u‖

namespace LocalOrder
variable {u z : EuclideanRealL2} {C : ℝ} (h : LocalOrder u z C)

include h in
theorem sign : ∀ᵐ x ∂volume, 0 ≤ u x * z x := by
  refine Lens.sign ((Lp.memLp u).integrable_mul (Lp.memLp z))
    ((Lp.stronglyMeasurable u).measurable.mul (Lp.stronglyMeasurable z).measurable) fun b => ?_
  rw [← b.inner]
  exact h.positive b

include h in
theorem bound : ∀ᵐ x ∂volume, |z x| ≤ C * |u x| := by
  let F (x : Coordinates 4) := C^2*(u x)^2 - (z x)^2
  have hm : Measurable F := (((Lp.stronglyMeasurable u).measurable.pow_const 2).const_mul _).sub
    ((Lp.stronglyMeasurable z).measurable.pow_const 2)
  have hi : Integrable F :=
    ((Lp.memLp u).integrable_sq.const_mul _).sub (Lp.memLp z).integrable_sq
  have hb (b : Lens) : 0 ≤ ∫ x, b.cut x^2 * F x := by
    have he := h.pairing b z
    rw [b.inner_norm,sq,mul_comm C,mul_assoc] at he
    have h₀ : ‖b.act z‖ ≤ C*‖b.act u‖ := by
      rcases (norm_nonneg (b.act z)).eq_or_lt with hz|hz
      · rw [← hz]; exact mul_nonneg h.nonnegative (norm_nonneg _)
      · exact le_of_mul_le_mul_left he hz
    simp_rw [F,mul_sub,mul_left_comm _ (C^2) _]
    rw [integral_sub ((b.integrable_energy u).const_mul _) (b.integrable_energy z),
      integral_const_mul,b.energy,b.energy,← mul_pow,sub_nonneg]
    exact pow_le_pow_left₀ (norm_nonneg _) h₀ _
  filter_upwards [Lens.sign hi hm hb] with x hx
  apply le_of_sq_le_sq _ (mul_nonneg h.nonnegative (abs_nonneg _))
  rw [sq_abs,mul_pow,sq_abs]
  exact sub_nonneg.mp hx

def ratio (u z : EuclideanRealL2) (C : ℝ) (x : Coordinates 4) :=
  max 0 (min C (z x/u x))

theorem measurable (u z : EuclideanRealL2) (C : ℝ) :
    Measurable (ratio u z C) := measurable_const.max (measurable_const.min
      ((Lp.stronglyMeasurable z).measurable.div (Lp.stronglyMeasurable u).measurable))

include h in
theorem range (x : Coordinates 4) : ratio u z C x ∈ Set.Icc (0:ℝ) C :=
  ⟨le_max_left _ _,max_le h.nonnegative (min_le_left _ _)⟩

include h in
theorem apply : ∀ᵐ x ∂volume, ratio u z C x * u x = z x := by
  filter_upwards [h.sign,h.bound] with x hs ht
  by_cases hu : u x = 0
  · rw [hu,abs_zero,mul_zero] at ht
    rw [hu,mul_zero,abs_nonpos_iff.mp ht]
  have hp : 0 ≤ z x / u x := by
    rw [show z x / u x = (u x*z x)/(u x)^2 by field_simp; ring]
    exact div_nonneg hs (sq_nonneg _)
  have hb : z x / u x ≤ C := by
    refine (le_abs_self _).trans ?_
    rw [abs_div]
    exact (div_le_iff₀ (abs_pos.mpr hu)).mpr ht
  rw [ratio,min_eq_right hb,max_eq_right hp,div_mul_cancel₀ _ hu]

end LocalOrder
end Critical.Shield.Alarm
