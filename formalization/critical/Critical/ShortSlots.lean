import Critical.ShortFubini
import Critical.ShortSign

/-! Products of scalar tests on endpoint measures. Only the finite
cutoff bound is used for interchanging expectation and space. -/
noncomputable section
namespace Critical.ShortTest
open FixedMass PAM4D MeasureTheory
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 320000
set_option synthInstance.maxHeartbeats 90000
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  {μ : Measure Ω} {ν : Measure E} [IsProbabilityMeasure μ] [IsFiniteMeasure ν]

structure Slot {X : Type*} [MeasurableSpace X] (F : X → ℝ) : Prop where
  meas : Measurable F
  bound : ∃ C : ℝ, ∀ x, |F x| ≤ C

def slotProd {X Y : Type*} (F : X → ℝ) (G : Y → ℝ) (p : X × Y) := F p.1 * G p.2

theorem Slot.prod {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {F : X → ℝ} {G : Y → ℝ} (f : Slot F) (g : Slot G) : Slot (slotProd F G) := by
  refine ⟨(f.meas.comp measurable_fst).mul (g.meas.comp measurable_snd),?_⟩
  obtain ⟨L,hL⟩ := f.bound
  obtain ⟨M,hM⟩ := g.bound
  refine ⟨L*M,fun p => ?_⟩
  rw [slotProd,abs_mul]
  exact mul_le_mul (hL _) (hM _) (abs_nonneg _) ((abs_nonneg _).trans (hL p.1))

theorem Slot.int {X : Type*} [MeasurableSpace X] {m : Measure X}
    {F G : X → ℝ} (f : Slot F) (hg : Integrable G m) :
    Integrable (fun x => F x * G x) m := by
  obtain ⟨L,hL⟩ := f.bound
  refine (hg.norm.const_mul L).mono' (f.meas.aestronglyMeasurable.mul hg.1) ?_
  filter_upwards with x
  rw [norm_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hL _) (norm_nonneg _)

theorem slotProd_integral {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {m : Measure X} {n : Measure Y} [IsFiniteMeasure m] [IsFiniteMeasure n]
    (F f : X → ℝ) (G g : Y → ℝ) :
    (∫ x, F x * f x ∂m) * (∫ y, G y * g y ∂n) =
      ∫ p, slotProd F G p * slotProd f g p ∂m.prod n := by
  rw [← integral_prod_mul]
  exact integral_congr_ae (.of_forall fun p => mul_mul_mul_comm _ _ _ _)

namespace Density
variable (r : Density μ ν)

def moment₂ (p : E × E) := ∫ x, r.two x p ∂μ
def moment₃ (p : (E × E) × E) := ∫ x, r.three x p ∂μ
def moment₄ (p : (E × E) × (E × E)) := ∫ x, r.four x p ∂μ

def raw (F : E → ℝ) (x : Ω) := ∫ y, F y * r.w x y ∂ν
def pair (F : E × E → ℝ) (x : Ω) := ∫ y, F y * r.two x y ∂ν.prod ν

omit [IsProbabilityMeasure μ] in
theorem mul_raw (F G : E → ℝ) (x : Ω) :
    r.raw F x * r.raw G x = r.pair (slotProd F G) x :=
  slotProd_integral F (r.w x) G (r.w x)

theorem mean_pair {F : E × E → ℝ} (h : Slot F) :
    (∫ x, r.pair F x ∂μ) = ∫ y, F y * r.moment₂ y ∂ν.prod ν := by
  obtain ⟨_,hb⟩ := h.bound
  exact r.swap_two F h.meas hb

theorem pair_int {F : E × E → ℝ} (h : Slot F) : Integrable (r.pair F) μ := by
  obtain ⟨_,hb⟩ := h.bound
  exact (r.weighted_two F h.meas hb).integral_prod_left

theorem pair_raw {F : E × E → ℝ} {G : E → ℝ} (hf : Slot F) (hg : Slot G) :
    (∫ x, r.pair F x * r.raw G x ∂μ) =
      ∫ p, slotProd F G p * r.moment₃ p ∂(ν.prod ν).prod ν := by
  have hh (x : Ω) : r.pair F x * r.raw G x =
      ∫ p, slotProd F G p * r.three x p ∂(ν.prod ν).prod ν :=
    slotProd_integral F (r.two x) G (r.w x)
  simp_rw [hh]
  obtain ⟨_,hb⟩ := (hf.prod hg).bound
  exact r.swap_three _ (hf.prod hg).meas hb

theorem pair_pair {F G : E × E → ℝ} (hf : Slot F) (hg : Slot G) :
    Integrable (fun x => r.pair F x * r.pair G x) μ ∧
    (∫ x, r.pair F x * r.pair G x ∂μ) =
      ∫ p, slotProd F G p * r.moment₄ p ∂(ν.prod ν).prod (ν.prod ν) := by
  have hh (x : Ω) : r.pair F x * r.pair G x =
      ∫ p, slotProd F G p * r.four x p ∂(ν.prod ν).prod (ν.prod ν) :=
    slotProd_integral F (r.two x) G (r.two x)
  simp_rw [hh]
  obtain ⟨_,hb⟩ := (hf.prod hg).bound
  exact ⟨(r.weighted_four _ (hf.prod hg).meas hb).integral_prod_left,
    r.swap_four _ (hf.prod hg).meas hb⟩

theorem covariance_pair {F G : E × E → ℝ} (hf : Slot F) (hg : Slot G) :
    (∫ x, r.pair F x * Third.center μ (r.pair G) x ∂μ) =
      ∫ p, slotProd F G p * (r.moment₄ p - slotProd r.moment₂ r.moment₂ p)
        ∂(ν.prod ν).prod (ν.prod ν) := by
  have hh := r.pair_pair hf hg
  have hi : Integrable r.moment₄ ((ν.prod ν).prod (ν.prod ν)) := r.mean_four
  have hk : Integrable (slotProd r.moment₂ r.moment₂) ((ν.prod ν).prod (ν.prod ν)) :=
    r.mean_two.mul_prod r.mean_two
  simp only [Third.center,mul_sub]
  rw [integral_sub hh.1 ((r.pair_int hf).mul_const _),
    integral_sub ((hf.prod hg).int hi) ((hf.prod hg).int hk),hh.2,
    integral_mul_const,r.mean_pair hf,r.mean_pair hg,slotProd_integral]

end Density
end Critical.ShortTest
