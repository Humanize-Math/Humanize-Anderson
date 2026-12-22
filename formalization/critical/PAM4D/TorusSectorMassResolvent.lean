import PAM4D.TorusSectorResolvent
import PAM4D.TorusContinuousSector
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Holomorphic sector free resolvent on the physical torus L² space
-/

open Filter Set
open scoped Topology
noncomputable section
namespace PAM4D
variable {L : ℝ} [Fact (0 < L)]
local notation "Op" => PhysicalTorusOperator L

theorem torusSectorResolvent_eq_of_bounds (m : ℂ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h₁ : ∀ k : Grid 4, a ≤ ‖m + (squareSum (periodicFrequency L k) : ℂ)‖)
    (h₂ : ∀ k : Grid 4, b ≤ ‖m + (squareSum (periodicFrequency L k) : ℂ)‖) :
    torusSectorResolvent m ha h₁ = torusSectorResolvent m hb h₂ := by
  ext f : 1
  apply (torusOperatorFourierBasis L).repr.injective
  ext k
  rw [torusSectorResolvent_repr,torusSectorResolvent_repr]

/-- Every admissible ray gives the same L² Fourier resolvent. -/
def torusSectorMassResolvent (m : ℂ) : Op := by
  classical
  by_cases hm : m ∈ torusAngledMassDomain
  · exact torusSectorResolvent m hm.choose_spec.2.2
      (torusFreeDenominator_angled_lower hm.choose_spec.1 hm.choose_spec.2.1.le)
  · exact 0

theorem torusSectorMassResolvent_eq {m : ℂ} (hm : m ∈ torusAngledMassDomain) {b : ℝ} (hb : 0 < b)
    (hDen : ∀ k : Grid 4, b ≤ ‖m + (squareSum (periodicFrequency L k) : ℂ)‖) :
    torusSectorMassResolvent (L := L) m = torusSectorResolvent m hb hDen := by
  rw [torusSectorMassResolvent, dif_pos hm]
  exact torusSectorResolvent_eq_of_bounds _ _ _ _ _

theorem torusSectorMassResolvent_eq_ray {u m : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re)
    (hm : 0 < (m*u).re) :
    torusSectorMassResolvent (L := L) m =
      torusSectorResolvent m hm (torusFreeDenominator_angled_lower hu huRe.le) :=
  torusSectorMassResolvent_eq ⟨u,hu,huRe,hm⟩ hm _

theorem torusSectorMassResolvent_eq_right {m : ℂ} (hm : 0 < m.re) :
    torusSectorMassResolvent (L := L) m = torusFreeResolvent m hm := by
  have hm' : 0 < (m*1).re := by simpa using hm
  rw [torusSectorMassResolvent_eq_ray norm_one (by simp) hm']
  exact torusSectorResolvent_eq_free _ _ _ hm

theorem torusSectorMassResolvent_sub {m n : ℂ} (hm : m ∈ torusAngledMassDomain)
    (hn : n ∈ torusAngledMassDomain) :
    torusSectorMassResolvent (L := L) m - torusSectorMassResolvent n =
      (n-m) • (torusSectorMassResolvent m * torusSectorMassResolvent n) := by
  obtain ⟨u,hu,huRe,hm⟩ := hm
  obtain ⟨v,hv,hvRe,hn⟩ := hn
  rw [torusSectorMassResolvent_eq_ray hu huRe hm,torusSectorMassResolvent_eq_ray hv hvRe hn]
  exact torusSectorResolvent_sub _ _ _ _ _ _

theorem torusSectorMassResolvent_continuousAt {m : ℂ} (hm : m ∈ torusAngledMassDomain) :
    ContinuousAt (torusSectorMassResolvent (L := L)) m := by
  obtain ⟨u,hu,huRe,hm⟩ := hm
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let b := (m*u).re / 2
  have hb : 0 < b := half_pos hm
  let C := b⁻¹*b⁻¹
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hU : Continuous (fun n : ℂ ↦ (n*u).re) := Complex.continuous_re.comp (continuous_id.mul continuous_const)
  have hN : ∀ᶠ n in 𝓝 m, b < (n*u).re :=
    hU.continuousAt.eventually (Ioi_mem_nhds (half_lt_self hm))
  have hClose : ∀ᶠ n in 𝓝 m, ‖n-m‖ < ε/(C+1) := by
    simpa only [Metric.mem_ball,dist_eq_norm] using Metric.ball_mem_nhds m (show 0 < ε/(C+1) by positivity)
  have hDen (n : ℂ) (hn : b ≤ (n*u).re) (k : Grid 4) :
      b ≤ ‖n + (squareSum (periodicFrequency L k) : ℂ)‖ :=
    hn.trans (torusFreeDenominator_angled_lower hu huRe.le k)
  filter_upwards [hN,hClose] with n hn hdist
  have hn' : 0 < (n*u).re := hb.trans hn
  have hm' : b ≤ (m*u).re := (half_lt_self hm).le
  rw [dist_eq_norm,torusSectorMassResolvent_eq ⟨u,hu,huRe,hn'⟩ hb (hDen n hn.le),
    torusSectorMassResolvent_eq ⟨u,hu,huRe,hm⟩ hb (hDen m hm')]
  have hBound := torusSectorResolvent_sub_norm_le n m hb hb (hDen n hn.le) (hDen m hm')
  rw [mul_assoc] at hBound
  refine hBound.trans_lt ?_
  change ‖n-m‖ * C < ε
  have h := (lt_div_iff₀ (by positivity : 0 < C+1)).mp hdist
  linarith only [h, norm_nonneg (n-m)]

theorem torusSectorMassResolvent_hasDerivAt {m : ℂ} (hm : m ∈ torusAngledMassDomain) :
    HasDerivAt (torusSectorMassResolvent (L := L)) (-(torusSectorMassResolvent m * torusSectorMassResolvent m)) m := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  let G := torusSectorMassResolvent (L := L) m
  have hNear : ∀ᶠ n in 𝓝[≠] m, n ∈ torusAngledMassDomain :=
    nhdsWithin_le_nhds (isOpen_torusAngledMassDomain.mem_nhds hm)
  have hLim : Tendsto (fun n ↦ -(torusSectorMassResolvent (L := L) n * G)) (𝓝[≠] m) (𝓝 (-(G * G))) :=
    (((torusSectorMassResolvent_continuousAt (L := L) hm).tendsto.mono_left nhdsWithin_le_nhds).mul
      tendsto_const_nhds).neg
  refine hLim.congr' ?_
  filter_upwards [hNear, self_mem_nhdsWithin] with n hn hnm
  have hne : n ≠ m := hnm
  rw [slope_def_module,torusSectorMassResolvent_sub hn hm,smul_smul]
  have hSign : (n-m)⁻¹ * (m-n) = -1 := by
    rw [show m-n = -(n-m) by ring,mul_neg,inv_mul_cancel₀ (sub_ne_zero.mpr hne)]
  rw [hSign, neg_one_smul]

end PAM4D
