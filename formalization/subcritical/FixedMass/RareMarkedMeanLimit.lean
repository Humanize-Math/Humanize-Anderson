import FixedMass.RareMarkedGramDensity
import FixedMass.RareWeakLinearPassage

/-! The projected marked mean and its scalar RG profile give the
marked Gram limit once the actual centered fluctuations vanish. -/

open Filter Function MeasureTheory PAM4D Set TopologicalSpace
open scoped BigOperators ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000

theorem tendsto_rareIterated_zero_of_bound (G : ℕ × ℕ → ℝ) (err : ℕ → ℝ)
    (hErr : Tendsto err atTop (𝓝 0))
    (hG : ∀ j ε, 0 < ε → ∀ᶠ n in atTop, |G (j,n)| ≤ err j+ε) :
    Tendsto G rareIteratedLimit (𝓝 0) := by
  apply rareIteratedLimit_tendsto_iff.mpr
  intro ε hε
  filter_upwards [hErr.eventually (Iio_mem_nhds (half_pos hε))] with j hj
  filter_upwards [hG j (ε/2) (half_pos hε)] with n hn
  rw [Real.dist_eq,sub_zero]
  linarith only [hn,hj]

namespace RareRayleighScales

theorem tendsto_marked_relative_log_time_shift (d : RareRayleighScales)
    (ell : ℕ → ℝ) (hEll : Tendsto ell atTop atTop) (j : ℕ) :
    Tendsto (fun n => Real.log (Real.sqrt (d.s j n))/ell n) atTop (𝓝 0) := by
  have hη : 0 < d.η j := d.hη₀ j
  have hS : Tendsto (fun n => Real.sqrt (d.s j n)) atTop (𝓝 (d.η j)) := by
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp (d.hs j)
    simpa only [s,Function.comp_def,Real.sqrt_sq hη.le] using h
  have hLog := (Real.continuousAt_log hη.ne').tendsto.comp hS
  simpa only [Function.comp_def,div_eq_mul_inv,mul_zero] using hLog.mul (tendsto_inv_atTop_zero.comp hEll)

theorem tendsto_marked_scalar_profile_at_relative_scale (d : RareRayleighScales)
    (ell : ℕ → ℝ) (hEll : Tendsto ell atTop atTop)
    (t : ℕ → ℝ) {tLimit : ℝ} (ht : Tendsto t atTop (𝓝 tLimit))
    (profile : ℝ → ℝ) (hProfile : ContinuousAt profile tLimit) :
    Tendsto (fun p : ℕ × ℕ => profile (t p.2+Real.log (Real.sqrt (d.s p.1 p.2))/ell p.2))
      rareIteratedLimit (𝓝 (profile tLimit)) := by
  refine tendsto_rareIterated_of_two_limits
    (a := fun j n => profile (t n+Real.log (Real.sqrt (d.s j n))/ell n))
    (b := fun _ => profile tLimit) ?_ tendsto_const_nhds
  intro j
  have hT := ht.add (d.tendsto_marked_relative_log_time_shift ell hEll j)
  rw [add_zero] at hT
  exact hProfile.tendsto.comp hT

def centeredMarkedSmoothing (d : RareRayleighScales) {α : ℝ} (hα : 0 < α) (j n : ℕ) :
    EuclideanRealL2 →L[ℝ] EuclideanRealL2 :=
  @rareCenteredSmoothing (d.L n) (d.hL₀ n) (α*d.s j n) (mul_nonneg hα.le (d.s_pos j n).le)

theorem tendsto_marked_centered_smoothing (d : RareRayleighScales) {α : ℝ} (hα : 0 < α)
    (f : EuclideanRealL2) :
    Tendsto (fun p : ℕ × ℕ => d.centeredMarkedSmoothing hα p.1 p.2 f) rareIteratedLimit (𝓝 f) := by
  let t (j : ℕ) := α*(d.η j)^2
  have ht (j : ℕ) : 0 < t j := mul_pos hα (sq_pos_of_pos (d.hη₀ j))
  have hT : Tendsto t atTop (𝓝 0) := by
    simpa only [t,zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero] using (d.hη.pow 2).const_mul α
  refine tendsto_rareIterated_of_two_limits (a := fun j n => d.centeredMarkedSmoothing hα j n f)
    (b := fun j => rareEuclideanHeatAtTime (t j) f) ?_ ((tendsto_rareEuclideanHeatAtTime_zero f).comp hT)
  intro j
  simp only [rareEuclideanHeatAtTime,dif_pos (ht j)]
  exact tendsto_rareCenteredHeat_strong d.L (fun n => α*d.s j n) d.hL₀
    (fun n => mul_pos hα (d.s_pos j n)) (ht j) d.hL ((d.hs j).const_mul α) f

/-- This is the deterministic last step of v9 `(Jweak)` on one pair of
tests. The error in the actual expected pairing is the projected mean
estimate, while `hScalar` is the scalar flow from `(rg)`. -/
theorem tendsto_marked_pairing_of_projected_mean (d : RareRayleighScales)
    {α μ : ℝ} (hα : 0 < α) (f k : EuclideanRealL2)
    (pair mean scalar : ℕ × ℕ → ℝ)
    (hScalar : Tendsto scalar rareIteratedLimit (𝓝 μ))
    (hCentered : Tendsto (fun p => pair p-mean p) rareIteratedLimit (𝓝 0))
    (hMean : let S (p : ℕ × ℕ) := d.centeredMarkedSmoothing hα p.1 p.2
      Tendsto (fun p => mean p-scalar p*⟪S p f,S p k⟫_ℝ) rareIteratedLimit (𝓝 0)) :
    Tendsto pair rareIteratedLimit (𝓝 (μ*⟪f,k⟫_ℝ)) := by
  let S (p : ℕ × ℕ) := d.centeredMarkedSmoothing hα p.1 p.2
  have hProd : Tendsto (fun p => scalar p*⟪S p f,S p k⟫_ℝ) rareIteratedLimit (𝓝 (μ*⟪f,k⟫_ℝ)) :=
    hScalar.mul ((d.tendsto_marked_centered_smoothing hα f).inner (d.tendsto_marked_centered_smoothing hα k))
  have hSum := (hCentered.add hMean).add hProd
  simp only [add_zero,zero_add] at hSum
  refine hSum.congr' (.of_forall fun p => ?_)
  change pair p-mean p+(mean p-scalar p*⟪S p f,S p k⟫_ℝ)+scalar p*⟪S p f,S p k⟫_ℝ = pair p
  ring

end RareRayleighScales
end FixedMass
