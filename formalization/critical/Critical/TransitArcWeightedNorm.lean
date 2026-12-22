import Critical.TransitArcWeightedCell

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Modulation
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance arcWeightedNormFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance arcWeightedNormTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 240000
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ}

open TwoLoop.Return
local notation "I" => Grid 4
variable (k : I)

open Shield.Alarm Shield.Alarm.Mass Seed Set
variable {w κ : ℝ} {x y : UnitTorus} {b : Seed.Cover w}


variable {W : Fin b.n → ℝ}

def weightedNorm (b : Seed.Cover w) (W : Fin b.n → ℝ) (u : H) :=
  Real.sqrt (∑ i, (W i * ‖slice b i u‖)^2)

theorem weighted_sq (b : Seed.Cover w) (W : Fin b.n → ℝ) (u : H) :
    (weightedNorm b W u)^2 = ∑ i, (W i * ‖slice b i u‖)^2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem weighted_dominate (hW : ∀ i, 1 ≤ W i) (u : H) :
    ‖u‖ ≤ weightedNorm b W u := by
  apply Real.le_sqrt_of_sq_le
  rw [← slice_squares b u]
  refine Finset.sum_le_sum fun i _ => ?_
  exact pow_le_pow_left₀ (norm_nonneg _) (le_mul_of_one_le_left (norm_nonneg _) (hW i)) 2

theorem CellDecay.norm (h : CellDecay b M κ A W) (ha : 0 ≤ A) (hW : ∀ i, 1 ≤ W i)
    (hw : 0 < w) (hu : w ≤ 1) (hk : 0 < κ) (u : H) :
    ‖M u‖ ≤ A*packing κ*weightedNorm b W u := by
  have hc := packing_nonneg κ
  have h₀ := weighted_dominate hW u
  have hw' := (norm_nonneg _).trans h₀
  by_cases hn : u = 0
  · rw [hn,map_zero,norm_zero]
    subst u
    positivity
  have hp := (norm_pos_iff.mpr hn).trans_le h₀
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
    (fun i => W i*‖slice b i u‖) (fun i => ‖slice b i v‖)
    (weighted_sq b W u).symm (slice_squares b v) hp hz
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
  refine (norm_sum_le _ _).trans (le_trans ?_ ht)
  refine Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans ?_
  exact Finset.sum_le_sum fun j _ => (h i j (slice_inside b i u) (slice_inside b j v)).trans_eq
    (by unfold K; ring)

end Critical.Trajectory.FirstContact.Outer.Modulation
