import Critical.ClockQuadratureBase
import FixedMass.Talenti

/-! Linear changes of variables for the weak four-dimensional Sobolev estimate. -/
noncomputable section
namespace Critical.Modes.Anisotropic
open PAM4D FixedMass MeasureTheory Matrix TwoLoop.Quadrature
open scoped Matrix ENNReal
set_option maxHeartbeats 950000

abbrev X := Coordinates 4

variable {u : X → ℝ} {du : Fin 4 → X → ℝ}

def along (du : Fin 4 → X → ℝ) (v : X) (x : X) : ℝ := ∑ i, v i * du i x

theorem along_mem (hd : ∀ i, MemLp (du i) 2 volume) (v : X) :
    MemLp (along du v) 2 volume :=
  memLp_finset_sum Finset.univ (f := fun i x => v i * du i x)
    (fun i _ => (hd i).const_mul _)

theorem split_test (L : X →L[ℝ] ℝ) (v : X) :
    L v = ∑ i, v i * L (Pi.single i 1) := by
  have he : ∑ i, v i • (Pi.single i 1 : X) = v := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  calc
    _ = L (∑ i, v i • (Pi.single i 1 : X)) := congrArg L he.symm
    _ = _ := by simp only [map_sum,map_smul,smul_eq_mul]

theorem directional_weak (hu : MemLp u 2 volume) (hd : ∀ i, MemLp (du i) 2 volume)
    (h : hasWeakGradient4 u du) (v : X) (f : X → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f) :
    (∫ x, u x * fderiv ℝ f x v) = -(∫ x, along du v x * f x) := by
  have hf' : MemLp f 2 volume := hf.continuous.memLp_of_hasCompactSupport hc
  have hg (i : Fin 4) : MemLp (fun x => fderiv ℝ f x (Pi.single i 1)) 2 volume :=
    ((hf.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hc.fderiv_apply ℝ _)
  have h₁ (x : X) : u x * fderiv ℝ f x v =
      ∑ i, v i * (u x * fderiv ℝ f x (Pi.single i 1)) := by
    rw [split_test _ v,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h₂ (x : X) : along du v x * f x = ∑ i, v i * (du i x * f x) := by
    rw [along,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [h₁,h₂]
  rw [integral_finset_sum _ (f := fun i x => v i * (u x * fderiv ℝ f x (Pi.single i 1)))
      (fun i _ => (hu.integrable_mul (hg i)).const_mul (v i)),
    integral_finset_sum _ (f := fun i x => v i * (du i x * f x))
      (fun i _ => ((hd i).integrable_mul hf').const_mul (v i))]
  simp_rw [integral_const_mul,h _ _ hf hc,mul_neg,Finset.sum_neg_distrib]

end Critical.Modes.Anisotropic
