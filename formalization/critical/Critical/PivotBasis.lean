import Critical.PivotMatch

/-! Transform the length and the twelve free velocities together.
After matching, the initial mass and variance no longer contain
a contribution proportional to the length velocity. -/
noncomputable section
namespace Critical.Tangent.Match
open Filter Set Topology
set_option maxHeartbeats 320000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {c d N g Q e l a w t u v : ℝ}

def trial (a w g : ℝ) : Velocity E →ₗ[ℝ] Velocity E where
  toFun x := (x.1,x.1*a+x.2.1,x.1*w+g*x.2.2.1,x.2.2.2)
  map_add' x y := by
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl)) <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_eq_mul] <;> ring
  map_smul' k x := by
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl)) <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_eq_mul] <;> ring

theorem split (f : Row E) (x : Data E) :
    f (trial a w g (l,x)) = l * f (1,a,w,0) + x.1 * f (0,1,0,0) +
      x.2.1 * f (0,0,g,0) + f (0,0,0,x.2.2) := by
  rw [← smul_eq_mul,← smul_eq_mul,← smul_eq_mul,← map_smul,← map_smul,← map_smul,
    ← map_add,← map_add,← map_add]
  simp [trial,mul_comm]

theorem sum_bounds {y z u v α β γ : ℝ}
    (hy : |y| ≤ α) (hz : |z| ≤ β) (hu : |u| ≤ γ) :
    |v*y+t*z+u| ≤ |v| * α+|t| * β+γ := by
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) hu)
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hz (abs_nonneg _))

structure Partials (f b : Row E) (c g e : ℝ) : Prop where
  scalar : |f (0,1,0,0) + 1| ≤ e
  noise : |f (0,0,g,0)| ≤ e
  matrix : ∀ H, |f (0,0,0,H)| ≤ e*‖H‖
  massVar : |b (0,1,0,0)| ≤ c*g^2
  noiseVar : |b (0,0,g,0)-g| ≤ e*g
  matrixVar : ∀ H, |b (0,0,0,H)| ≤ c*g^2*‖H‖

namespace Partials
variable {f b : Row E} (h : Partials f b c g e)
include h

theorem initial_mass (hf : f (1,a,w,0) = 0) (l : ℝ) (x : Data E) :
    |f (trial a w g (l,x)) + x.1| ≤ e * expense x.1 x.2.1 ‖x.2.2‖ := by
  rw [split,hf,mul_zero,zero_add,expense,abs_norm]
  have hh := sum_bounds (v := x.1) (t := x.2.1) h.scalar h.noise (h.matrix x.2.2)
  exact (le_of_eq (congrArg abs (by ring))).trans (hh.trans_eq (by ring))

theorem initial_variance (hb : b (1,a,w,0) = 0) (l : ℝ) (x : Data E) :
    |b (trial a w g (l,x)) - g*x.2.1| ≤ e*g*|x.2.1| + c*g^2*(|x.1|+|‖x.2.2‖|) := by
  rw [split,hb,mul_zero,zero_add,abs_norm]
  have hh := sum_bounds (v := x.1) (t := x.2.1) h.massVar h.noiseVar (h.matrixVar x.2.2)
  exact (le_of_eq (congrArg abs (by ring))).trans (hh.trans_eq (by ring))

end Partials
end Critical.Tangent.Match
