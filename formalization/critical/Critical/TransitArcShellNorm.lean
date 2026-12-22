import Critical.TransitArcShellSum

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Modulation
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance arcShellNormFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance arcShellNormTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 240000
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ}

open TwoLoop.Return
local notation "I" => Grid 4
variable (k : I)

open Shield.Alarm Shield.Alarm.Mass Seed Set
variable {w κ : ℝ} {x y : UnitTorus} {b : Seed.Cover w}

theorem SpatialPair.norm (h : SpatialPair M w κ A) (ha : 0 ≤ A)
    (hw : 0 < w) (hu : w ≤ 1) (hk : 0 < κ) :
    ‖M‖ ≤ A*packing κ := by
  obtain ⟨b⟩ := Seed.cover hw
  have hc := packing_nonneg κ
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  by_cases hn : u = 0
  · simp [hn]
  have h₀ := norm_pos_iff.mpr hn
  let v := M u
  rcases (norm_nonneg v).eq_or_lt with hz|hz
  · change ‖v‖ ≤ _
    rw [← hz]
    positivity
  let K (i j : Fin b.n) := A*Real.exp (-κ*(dist (b.center i) (b.center j)/w))
  have hs : ∀ i j, K i j = K j i := fun i j => by unfold K; rw [dist_comm]
  have hr : ∀ i, ∑ j, K i j ≤ A*packing κ := by
    intro i
    unfold K
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (decay_sum b hw hu hk _) ha
  have ht := shell_schur K (fun _ _ => mul_nonneg ha (Real.exp_pos _).le) hs hr
    (fun i => ‖slice b i u‖) (fun i => ‖slice b i v‖)
    (slice_squares b u) (slice_squares b v) h₀ hz
  have he : ‖v‖^2 = ‖∑ i, ∑ j, ⟪M (slice b i u),slice b j v⟫_ℂ‖ := by
    simp_rw [← inner_sum,slice_sum]
    rw [← sum_inner,← map_sum,slice_sum]
    change ‖v‖^2 = ‖⟪v,v⟫_ℂ‖
    rw [inner_self_eq_norm_sq_to_K,norm_pow]
    change _ = ‖(‖v‖:ℂ)‖^2
    rw [Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
  apply le_of_mul_le_mul_right _ hz
  change ‖v‖*‖v‖ ≤ _
  rw [← sq,he]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
      h (slice_inside b i u) (slice_inside b j v))).trans ht)

end Critical.Trajectory.FirstContact.Outer.Modulation
