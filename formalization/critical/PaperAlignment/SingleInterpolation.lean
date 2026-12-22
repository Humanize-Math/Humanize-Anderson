import Critical.Observable

/-! Part II, §19. Keep the modulus inside every expectation in both
extrapolations. No independence of the grids is used. -/
noncomputable section
namespace Critical.Readout.Absolute
open PAM4D FixedMass MeasureTheory Filter Topology Finset
open scoped FixedMass
set_option maxHeartbeats 480000

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {F G H : Ω → ℝ} {a b : ℝ} {n : ℕ}

def err (μ : Measure Ω) (F G : Ω → ℝ) := ∫ ω, |F ω - G ω| ∂μ

theorem err_symm (μ : Measure Ω) (F G : Ω → ℝ) : err μ F G = err μ G F :=
  integral_congr_ae (ae_of_all _ fun _ => abs_sub_comm _ _)

theorem triangle (hf : Integrable F μ) (hg : Integrable G μ) (hh : Integrable H μ)
    (h₁ : err μ F G ≤ a) (h₂ : err μ G H ≤ b) : err μ F H ≤ a + b := by
  refine le_trans (integral_mono (hf.sub hh).abs ((hf.sub hg).abs.add (hg.sub hh).abs)
    (fun ω => abs_sub_le _ _ _)) ?_
  rw [integral_add' (hf.sub hg).abs (hg.sub hh).abs]
  exact add_le_add h₁ h₂

theorem affine (μ : Measure Ω) (c d : ℝ) (F G : Ω → ℝ) :
    err μ (fun x => c * (F x - d)) (fun x => c * (G x - d)) = |c| * err μ F G := by
  unfold err
  simp_rw [← mul_sub,sub_sub_sub_cancel_right,abs_mul,integral_const_mul]

def extendGrid (n : ℕ) (f : ℕ → Ω → ℝ) (x : Ω) :=
  extrapolate n (fun j => f j x)

theorem integrable_grid {f : ℕ → Ω → ℝ} (hf : ∀ j ∈ range n, Integrable (f (j+1)) μ) :
    Integrable (extendGrid n f) μ := by
  unfold extendGrid extrapolate
  simp only [smul_eq_mul]
  exact integrable_finset_sum _ (fun j hj => (hf j hj).const_mul _)

theorem compare {f g : ℕ → Ω → ℝ}
    (hf : ∀ j ∈ range n, Integrable (f (j+1)) μ)
    (hg : ∀ j ∈ range n, Integrable (g (j+1)) μ)
    (he : ∀ j ∈ range n, err μ (f (j+1)) (g (j+1)) ≤ a) :
    err μ (extendGrid n f) (extendGrid n g) ≤ weightSum n * a := by
  let W (j : ℕ) (x : Ω) := |omega n (j+1)| * |f (j+1) x - g (j+1) x|
  have hw (j) (hj : j ∈ range n) : Integrable (W j) μ :=
    ((hf j hj).sub (hg j hj)).abs.const_mul _
  refine le_trans (integral_mono ((integrable_grid hf).sub (integrable_grid hg)).abs
    (integrable_finset_sum _ hw) ?_) ?_
  · intro x
    change |extrapolate n (fun j => f j x) - extrapolate n (fun j => g j x)| ≤ _
    rw [extrapolate_diff,extrapolate]
    exact (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun _ _ => by rw [smul_eq_mul,abs_mul])
  rw [integral_finset_sum _ hw,weightSum,sum_mul]
  refine sum_le_sum fun j hj => ?_
  unfold W
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (he j hj) (abs_nonneg _)

variable [IsProbabilityMeasure μ] {p : Data} {V : Operator} {M : ℝ} {Z : ℕ → Ω → Operator}

def line (p : Data) (Z : ℕ → Ω → Operator) (j : ℕ) (ω : Ω) := entry p.e (Z j ω)

theorem integrable_line (h : DampedLine p V M Z) {j : ℕ} (hj : j ≤ p.n) :
    Integrable (line p Z j) μ :=
  (integrable_const M).mono' (h.measurable j hj).aestronglyMeasurable
    (ae_of_all _ fun ω => (Real.norm_eq_abs _).trans_le ((entry_le p.unit _).trans (h.bound j hj ω)))

theorem line_error (μ : Measure Ω) [IsProbabilityMeasure μ] (h : DampedLine p V M Z) :
    err μ (extendGrid p.n (line p Z)) (line p Z 0) ≤ interpolationCost p.n V M := by
  have hh : Integrable (extendGrid p.n (line p Z)) μ :=
    integrable_grid (fun _ hj => integrable_line h (mem_range.mp hj))
  refine le_trans (integral_mono (hh.sub (integrable_line h (Nat.zero_le _))).abs
    (integrable_const (interpolationCost p.n V M)) ?_) ?_
  · intro ω
    obtain ⟨T,ht,hs⟩ := h.inverses ω
    change |extrapolate p.n (fun j => entry p.e (Z j ω)) - entry p.e (Z 0 ω)| ≤ _
    rw [← entry_extrapolate, entry_diff]
    exact (entry_le p.unit _).trans (inverse_interpolation
      (Z := fun j => Z j ω) ht hs le_rfl (fun j hj => h.bound j hj ω))
  simp

end Critical.Readout.Absolute
