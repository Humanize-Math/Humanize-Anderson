import Critical.AlarmSobolev
import FixedMass.RareBaselineFreeForm
import FixedMass.RareExactFormEnergy

/-! Talenti's cited inequality applied to the actual Euclidean
solutions, including the comparison when positive terms are retained.
The comparison operators below are the Euclidean heat corrections. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory
open scoped InnerProductSpace Topology
set_option maxHeartbeats 650000

structure Profile (h u f : EuclideanRealL2) {s : ℝ} (hs : 0 < s) where
  du : Fin 4 → EuclideanRealL2
  gradient : hasWeakGradient4 u (fun i => du i)
  form : gradientEnergy4 (fun i => du i) + ⟪u,rareEuclideanCorrection hs u⟫_ℝ -
    (∫ x, h x * (u x)^2) ≤ ⟪u,f⟫_ℝ

variable {h u f : EuclideanRealL2} {s : ℝ} {hs : 0 < s}

private theorem pairing (u v : EuclideanRealL2) : ⟪u,v⟫_ℝ = ∫ x, u x * v x := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  exact .of_forall fun x => (show v x * u x = u x * v x from mul_comm _ _)

def Profile.energy (d : Profile h u f hs) (ht : TalentiSharpSobolev4) :
    Energy h u f (rareEuclideanCorrection hs) := by
  have hh := ht u (fun i => d.du i) (Lp.memLp u) (fun i => Lp.memLp (d.du i)) d.gradient
  let a := memLp_sq_of_memLp_four hh.1
  let q := a.toLp _
  have hq : ∀ᵐ x ∂volume, q x = u x ^ 2 := a.coeFn_toLp
  refine ⟨gradientEnergy4 (fun i => d.du i),q,?_,?_⟩
  · have hn : ‖q‖^2 = ∫ x, (u x)^4 := by
      rw [← real_inner_self_eq_norm_sq,pairing]
      apply integral_congr_ae
      filter_upwards [hq] with x hx
      rw [hx]
      ring
    rw [← hn,Real.sqrt_sq (norm_nonneg _)] at hh
    exact hh.2
  · have he : ⟪h,q⟫_ℝ = ∫ x, h x * (u x)^2 := by
      rw [pairing]
      apply integral_congr_ae
      filter_upwards [hq] with x hx
      rw [hx]
    rw [he]
    exact d.form

theorem profile {μ : ℝ} (hμ : 0 < μ) (B : Coordinates 4 → ℝ)
    (hB : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), 0 ≤ B x)
    (hu : MemLp (⇑u) 4 volume) (hBu : Integrable (fun x => B x*u x))
    (hEq : hasWeakNegativeLaplacian4 u (fun x =>
      (f - rareEuclideanCorrection hs u : EuclideanRealL2) x + rareFormFirstSource h B μ u x)) :
    Nonempty (Profile h u f hs) := by
  let F := f - rareEuclideanCorrection hs u
  obtain ⟨du,hg,_,he⟩ := rare_form_energy_of_L4_weakEquation u F h B
    (Lp.memLp h) hu hμ hB hBu hEq
  have hp : 0 ≤ μ * (∫ x, B x * (u x)^2) := mul_nonneg hμ.le
    (integral_nonneg_of_ae (hB.mono fun _ hx => mul_nonneg hx (sq_nonneg _)))
  refine ⟨⟨du,hg,?_⟩⟩
  rw [← pairing F u,real_inner_comm u F,show F = f - rareEuclideanCorrection hs u from rfl,inner_sub_right] at he
  linarith only [he,hp]

def comparison (ht : TalentiSharpSobolev4) (t : ℕ → ℝ) (hp : ∀ j, 0 < t j)
    (hl : t 0 ≤ 1) (R : ℕ → RealOp) (p : ∀ j f, Profile h (R j f) f (hp j)) :
    Comparison h where
  C j := rareEuclideanCorrection (hp j)
  D := rareEuclideanCorrection zero_lt_one
  R := R
  corr_symm j x y := (rareEuclideanCorrection_inner_symmetric (hp j) x y).symm
  final_symm x y := (rareEuclideanCorrection_inner_symmetric zero_lt_one x y).symm
  corr_pos j := rareEuclideanCorrection_form_nonneg (hp j)
  final_pos := rareEuclideanCorrection_form_nonneg zero_lt_one
  increase x := by
    rw [ContinuousLinearMap.sub_apply,inner_sub_right]
    exact sub_nonneg.mpr (rareEuclideanCorrection_form_antitone (hp 0) hl x)
  energy j f := (p j f).energy ht
  free f := rare_baseline_free_form_lower _ (p 0 f).du (p 0 f).gradient

end Critical.Shield.Alarm

