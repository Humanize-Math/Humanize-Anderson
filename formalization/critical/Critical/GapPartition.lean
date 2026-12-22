import Critical.Gap
import PAM4D.BoundedKernelHilbertSchmidt
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Local positivity of the correction in (T:mask)

The mask is tested on the smoothed vector, not the original localized
vector. This permits a small amount of leakage off the enlarged patch.
For the actual torus multiplier the leakage is bounded by the exterior
L² mass. The smearing operator need not be self-adjoint.
-/

noncomputable section
namespace Critical.Screen
open PAM4D FixedMass MeasureTheory
open scoped FixedMass InnerProductSpace ContinuousMap
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000

structure Mask (K : UnitTorusOperator) : Prop where
  real : ∀ u, (⟪u,K u⟫_ℂ).im = 0
  nonneg : ∀ u, 0 ≤ (⟪u,K u⟫_ℂ).re
  upper : ∀ u, (⟪u,K u⟫_ℂ).re ≤ ‖u‖^2

def correction (M t : ℝ) (Φ K : UnitTorusOperator) : UnitTorusOperator :=
  ((M/t:ℝ):ℂ) • (Φ.adjoint * K * Φ)

def loss (K : UnitTorusOperator) (v : UnitTorusL2) : ℝ :=
  (⟪v,(1-K) v⟫_ℂ).re

theorem loss_eq (K : UnitTorusOperator) (v : UnitTorusL2) :
    loss K v = ‖v‖^2 - (⟪v,K v⟫_ℂ).re := by
  rw [loss,ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,inner_sub_right,
    Complex.sub_re,(inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v).trans (Complex.ofReal_pow _ _).symm,
    Complex.ofReal_re,show algebraMap ℝ ℝ ‖v‖ = ‖v‖ by rfl]

theorem correction_inner (M t : ℝ) (Φ K : UnitTorusOperator) (u : UnitTorusL2) :
    ⟪u,correction M t Φ K u⟫_ℂ = ((M/t:ℝ):ℂ) * ⟪Φ u,K (Φ u)⟫_ℂ := by
  rw [correction,ContinuousLinearMap.smul_apply,inner_smul_right,
    ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.adjoint_inner_right]

namespace Mask
variable {K Φ : UnitTorusOperator} (h : Mask K) {M t δ : ℝ}

include h in
theorem loss_nonneg (v : UnitTorusL2) : 0 ≤ loss K v := by
  rw [loss_eq]
  exact sub_nonneg.mpr (h.upper _)

include h in
theorem correction_real (M t : ℝ) (Φ : UnitTorusOperator) (u : UnitTorusL2) :
    (⟪u,correction M t Φ K u⟫_ℂ).im = 0 := by
  rw [correction_inner,Complex.im_ofReal_mul,h.real,mul_zero]

include h in
theorem correction_nonneg (hM : 0 ≤ M) (ht : 0 < t) (Φ : UnitTorusOperator)
    (u : UnitTorusL2) : 0 ≤ (⟪u,correction M t Φ K u⟫_ℂ).re := by
  rw [correction_inner,Complex.re_ofReal_mul]
  exact mul_nonneg (div_nonneg hM ht.le) (h.nonneg _)

private theorem half_raise (hM : 0 ≤ M) (ht : 0 < t) (u : UnitTorusL2)
    (hP : δ/4*‖u‖^2 ≤ ‖Φ u‖^2) (hL : loss K (Φ u) ≤ δ/8*‖u‖^2) :
    (M/2)/t*‖Φ u‖^2 ≤ (⟪u,correction M t Φ K u⟫_ℂ).re := by
  rw [loss_eq] at hL
  rw [correction_inner,Complex.re_ofReal_mul,
    show (M/2)/t*‖Φ u‖^2 = M/t*(‖Φ u‖^2/2) by ring]
  exact mul_le_mul_of_nonneg_left (by linarith only [hP,hL]) (by positivity)

include h in
theorem raise (hM : 24 ≤ M) (ht : 0 < t) (_hd : 0 < δ) (u : UnitTorusL2)
    (hP : δ/4*‖u‖^2 ≤ ‖Φ u‖^2) (hL : loss K (Φ u) ≤ δ/8*‖u‖^2) :
    3*δ/t * ‖u‖^2 ≤ (⟪u,correction M t Φ K u⟫_ℂ).re := by
  rw [loss_eq] at hL
  have hl : δ/8*‖u‖^2 ≤ (⟪Φ u,K (Φ u)⟫_ℂ).re := by linarith only [hL,hP]
  rw [correction_inner,Complex.re_ofReal_mul,
    show 3*δ/t * ‖u‖^2 = 24/t * (δ/8*‖u‖^2) by ring]
  exact (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 24/t)).trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hM ht.le) (h.nonneg _))

include h in
/-- Use the half of the detected energy which survives leakage as a
patch with effective strength M/2 in the existing gap induction. -/
theorem patch {A B : Form} (hM : 24 ≤ M) (ht : 0 < t) (hd : 0 < δ)
    (u : UnitTorusDomain)
    (he : energy B ht u = energy A ht u +
      (⟪(u : UnitTorusL2),correction M t Φ K u⟫_ℂ).re)
    (hl : energy A ht u < 5*δ/t*mass u →
      Detect t δ (mass u) (energy A ht u) (‖Φ u‖^2) ∧ loss K (Φ u) ≤ δ/8*mass u) :
    Patch A B ht δ u := by
  have hn : 0 ≤ M := by linarith
  constructor
  · rw [he]
    exact le_add_of_nonneg_right (h.correction_nonneg hn ht Φ u)
  intro hlow
  obtain ⟨hD,hL⟩ := hl hlow
  have hh := hD.bound (mass_nn u) hd ht hlow
  refine ⟨‖Φ u‖^2,M/2,by linarith,hD,?_⟩
  rw [he]
  refine add_le_add le_rfl (half_raise hn ht (u : UnitTorusL2) ?_ hL)
  change δ/4*mass u ≤ _
  linarith only [hh]

end Mask


/-- Multiplication by a real continuous torus mask, extended complex linearly. -/
def multiplication (m : C(UnitTorus, ℝ)) : UnitTorusOperator :=
  torusMultiplication ⟨fun x => (m x : ℂ),Complex.continuous_ofReal.comp m.continuous⟩

theorem multiplication_inner (m : C(UnitTorus, ℝ)) (v : UnitTorusL2) :
    ⟪v,multiplication m v⟫_ℂ = ((∫ x, m x * ‖v x‖^2 ∂(volume : Measure UnitTorus) : ℝ):ℂ) := by
  rw [L2.inner_def,← integral_complex_ofReal]
  apply integral_congr_ae
  let g : C(UnitTorus, ℂ) := ⟨fun x => (m x : ℂ),Complex.continuous_ofReal.comp m.continuous⟩
  filter_upwards [torusMultiplication_coe g v] with x hx
  change ⟪v x,torusMultiplication g v x⟫_ℂ = _
  rw [hx,← smul_eq_mul,inner_smul_right,
    (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (v x)).trans (Complex.ofReal_pow _ _).symm,
    Complex.ofReal_mul]
  rfl

private theorem multiplied_integrable (m : C(UnitTorus, ℝ))
    (hm : ∀ x, m x ∈ Set.Icc (0:ℝ) 1) (v : UnitTorusL2) :
    Integrable (fun x => m x * ‖v x‖^2) (volume : Measure UnitTorus) := by
  have hv : Integrable (fun x : UnitTorus => ‖v x‖^2) :=
    (Lp.memLp v).integrable_norm_pow (p := 2) (by decide)
  refine hv.mono' (m.continuous.aestronglyMeasurable.mul hv.aestronglyMeasurable)
    (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (hm x).1 (sq_nonneg _))]
  exact mul_le_of_le_one_left (sq_nonneg _) (hm x).2

theorem multiplication_mask (m : C(UnitTorus, ℝ)) (hm : ∀ x, m x ∈ Set.Icc (0:ℝ) 1) :
    Mask (multiplication m) where
  real v := by rw [multiplication_inner,Complex.ofReal_im]
  nonneg v := by
    rw [multiplication_inner,Complex.ofReal_re]
    exact integral_nonneg fun x => mul_nonneg (hm x).1 (sq_nonneg _)
  upper v := by
    rw [multiplication_inner,Complex.ofReal_re,← complexL2_integral_norm_sq]
    exact integral_mono (multiplied_integrable m hm v)
      ((Lp.memLp v).integrable_norm_pow (p := 2) (by decide))
      fun x => mul_le_of_le_one_left (sq_nonneg _) (hm x).2

/-- Only the L² mass outside the region where the physical mask is
identically one can be lost. -/
theorem multiplication_loss (m : C(UnitTorus, ℝ)) (hm : ∀ x, m x ∈ Set.Icc (0:ℝ) 1)
    (E : Set UnitTorus) (hE : MeasurableSet E) (he : ∀ x ∈ E, m x = 1) (v : UnitTorusL2) :
    loss (multiplication m) v ≤ ∫ x in Eᶜ, ‖v x‖^2 ∂(volume : Measure UnitTorus) := by
  let F (x : UnitTorus) := ‖v x‖^2
  have hv : Integrable F := (Lp.memLp v).integrable_norm_pow (p := 2) (by decide)
  have hi := multiplied_integrable m hm v
  rw [loss_eq,multiplication_inner,Complex.ofReal_re,← complexL2_integral_norm_sq,
    ← integral_sub hv hi,← integral_indicator hE.compl]
  refine integral_mono (hv.sub hi) (hv.indicator hE.compl) (fun x => ?_)
  by_cases hx : x ∈ E
  · simp [hx,he x hx,F]
  · rw [Set.indicator_of_mem (Set.mem_compl hx)]
    exact sub_le_self _ (mul_nonneg (hm x).1 (sq_nonneg _))

/-- The concrete local estimate for a low-energy vector with a small
exterior tail after smoothing. -/
theorem multiplication_raise {Φ : UnitTorusOperator} {M t δ : ℝ}
    (m : C(UnitTorus, ℝ)) (hm : ∀ x, m x ∈ Set.Icc (0:ℝ) 1)
    (E : Set UnitTorus) (hE : MeasurableSet E) (he : ∀ x ∈ E, m x = 1)
    (hM : 24 ≤ M) (ht : 0 < t) (hd : 0 < δ) (u : UnitTorusL2)
    (hP : δ/4*‖u‖^2 ≤ ‖Φ u‖^2)
    (hL : (∫ x in Eᶜ, ‖Φ u x‖^2 ∂(volume : Measure UnitTorus)) ≤ δ/8*‖u‖^2) :
    3*δ/t * ‖u‖^2 ≤ (⟪u,correction M t Φ (multiplication m) u⟫_ℂ).re :=
  (multiplication_mask m hm).raise hM ht hd u hP ((multiplication_loss m hm E hE he (Φ u)).trans hL)

end Critical.Screen
