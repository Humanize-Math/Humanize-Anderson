import PaperAlignment.CommonPhiRadial

/-! The radial transition has a smooth periodic lift. Near the cut
locus it is identically zero, and near its support the squared radius
is locally a single Euclidean quadratic polynomial. -/
noncomputable section
namespace Critical.Shield.Prescribed.Phi
open PAM4D FixedMass MeasureTheory Modes Seed Filter Set Topology
open ProbabilityTheory
open scoped FixedMass NNReal InnerProductSpace ComplexConjugate
local instance commonPhiSmoothFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 800000

local notation "X" => Coordinates 4
variable {G : KineticMatrix} {hG : matrixCube G (1/8)} {σ t n : ℝ}

open scoped ContDiff

theorem radius_continuous : Continuous radiusSq := by
  unfold radiusSq
  fun_prop

theorem projection_continuous : Continuous (torusProjection4 1) := by
  unfold torusProjection4
  fun_prop

private theorem round_near {a : ℝ} (ha : |a - (round a:ℝ)| < 1/2) :
    ∀ᶠ u in 𝓝 a, round u = round a := by
  have hc : Continuous (fun u : ℝ => |u-(round a:ℝ)|) := by fun_prop
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds ha)] with u hu
  have hb := abs_lt.mp hu
  apply sub_eq_zero.mp
  rw [← round_sub_intCast,round_eq_zero_iff]
  exact ⟨hb.1.le,hb.2⟩

private theorem square_lift (x : X) (j : Fin 4) :
    dist (torusProjection4 1 x j) 0 ^2 = (x j - (round (x j):ℝ))^2 := by
  change dist (x j : AddCircle (1:ℝ)) 0 ^2 = _
  rw [dist_zero_right,AddCircle.norm_eq,inv_one,one_mul,mul_one,sq_abs]

private theorem radius_lift (hu : t ≤ 1) {x : X}
    (hx : radiusSq (torusProjection4 1 x) ≤ t/100) :
    ∀ᶠ u in 𝓝 x, radiusSq (torusProjection4 1 u) =
      ∑ j : Fin 4, (u j - (round (x j):ℝ))^2 := by
  have hs (j : Fin 4) : ∀ᶠ u in 𝓝 x, round (u j) = round (x j) := by
    have ht : Tendsto (fun u : X => u j) (𝓝 x) (𝓝 (x j)) := (continuous_apply j).continuousAt
    refine ht.eventually (round_near (a:=x j) ?_)
    have hl := (Finset.single_le_sum (f:=fun i => dist (torusProjection4 1 x i) 0 ^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans hx
    rw [square_lift] at hl
    apply (sq_lt_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1/2)).mp
    rw [sq_abs]
    linarith only [hl,hu]
  filter_upwards [eventually_all.mpr hs] with u hu'
  exact Finset.sum_congr rfl fun j _ => (square_lift u j).trans (by rw [hu' j])

theorem weight_smooth (ht : 0 < t) (hu : t ≤ 1) : ContDiff ℝ ∞ (weight t) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : radiusSq (torusProjection4 1 x) ≤ t/100
  · let Q (u : X) := ∑ j : Fin 4, (u j - (round (x j):ℝ))^2
    have hc : ContDiff ℝ ∞ Q := ContDiff.sum fun j _ =>
      ((contDiff_apply ℝ ℝ j).sub contDiff_const).pow 2
    have hf : ContDiff ℝ ∞ (fun u => Real.smoothTransition ((t/100-Q u)/(3*t/400))) :=
      Real.smoothTransition.contDiff.comp ((contDiff_const.sub hc).div_const _)
    refine hf.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [radius_lift hu hx] with u hh
    rw [weight,radial,hh]
  have hc := radius_continuous.comp projection_continuous
  refine (contDiff_const (c:=(0:ℝ))).contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds (not_le.mp hx))] with u hh
  exact radial_outer ht _ (le_of_lt hh)

#print axioms weight_smooth
end Critical.Shield.Prescribed.Phi
