import Critical.PivotGeometry
import Critical.TangentMatrix

/-! Initial mass and variance are linear readings in the physical
velocities. The scalar coordinate is measured in units of s₀⁻².
Eliminate it before comparing the covariance derivative to its
continuum value. -/
noncomputable section
namespace Critical.Tangent.Match
open Filter Set Topology
set_option maxHeartbeats 320000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {c d N g Q e l a w t u v : ℝ}

abbrev Velocity (E : Type*) := ℝ × Data E
abbrev Row (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  Velocity E →ₗ[ℝ] ℝ

variable (f : Row E)

def along (w : ℝ) := -f (1,0,w,0) / f (0,1,0,0)

theorem shift (w a : ℝ) : f (1,a,w,0) = f (1,0,w,0) + a * f (0,1,0,0) := by
  rw [← smul_eq_mul,← map_smul,← map_add]
  simp

theorem cancel (hf : f (0,1,0,0) ≠ 0) (w : ℝ) : f (1,along f w,w,0) = 0 := by
  rw [shift,along,div_mul_cancel₀ _ hf,add_neg_cancel]

theorem solved (hf : f (0,1,0,0) ≠ 0) (h : f (1,a,w,0) = 0) : a = along f w := by
  rw [shift] at h
  exact (eq_div_iff hf).mpr (eq_neg_of_add_eq_zero_right h)

theorem affine (v w : ℝ) : f (1,0,w,0) = f (1,0,v,0) + (w-v) * f (0,0,1,0) := by
  rw [← smul_eq_mul,← map_smul,← map_add]
  simp

def reduced (b : Row E) (w : ℝ) := b (1,along f w,w,0)
def coefficient (b : Row E) := b (0,0,1,0) - f (0,0,1,0) / f (0,1,0,0) * b (0,1,0,0)

theorem formula (b : Row E) (w : ℝ) :
    reduced f b w = reduced f b 0 + w*coefficient f b := by
  unfold reduced
  rw [shift,shift b 0,along,along,affine f 0 w,affine b 0 w]
  unfold coefficient
  ring

theorem bracket {x y : ℝ} (hl : x + (-t)*y < 0) (hu : 0 < x+t*y) (ht : 0 < t) :
    ∃! w : ℝ, x+w*y = 0 := by
  have hh : 0 < t*y := by linarith only [hl,hu]
  have hy := pos_of_mul_pos_right hh ht.le
  refine ⟨-x/y,?_,?_⟩
  · dsimp only
    rw [div_mul_cancel₀ _ hy.ne',add_neg_cancel]
  intro w hw
  exact (eq_div_iff hy.ne').mpr (eq_neg_of_add_eq_zero_right hw)

theorem localize {x y : ℝ} (hl : x + (-t)*y < 0) (hu : 0 < x+t*y)
    (ht : 0 < t) (h : x+w*y = 0) : |w| ≤ t := by
  have hh : 0 < t*y := by linarith only [hl,hu]
  have hy := pos_of_mul_pos_right hh ht.le
  exact abs_le.mpr ⟨le_of_mul_le_mul_right (by linarith only [hl,h]) hy,
    le_of_mul_le_mul_right (by linarith only [hu,h]) hy⟩

end Critical.Tangent.Match
