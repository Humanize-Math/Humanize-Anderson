import Critical.AnnulusFreeGradientPairFee

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance gradientDifferenceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap

open Tangent.Cylindrical

namespace Room

variable (h : s.Room w)
local instance gradientDifferenceSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance gradientDifferenceBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {π : ℕ → H →L[ℝ] RealTorusL2} {θ : ℕ → ℝ} {a : ℕ → ℕ → Ω} {z : ℕ → Ω}
  {D : Operator} {d : H}

variable (π : ℕ → H →L[ℝ] RealTorusL2)

open Spatial.Fourth
local notation "V" => UnitTorusL2
local notation "fee" => fun i => q.setup.M / (s.grid.t (i+1))

local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus

variable {k : ℕ} {a : Contact (ℕ → Ω) β} {t : ℝ} {ht : 0 < t} {κ r C : ℝ} {F : ℕ → ℝ}

private theorem pair_norm {u v u' v' : V} {T U : Op} {ε : ℝ} (he : 0 < ε) :
    ‖⟪T u,v⟫_ℂ - ⟪U u',v'⟫_ℂ‖ ≤
      ε * ‖⟪T (((ε⁻¹:ℝ):ℂ) • (u-u')),v⟫_ℂ‖ +
      ε * ‖⟪U u',((ε⁻¹:ℝ):ℂ) • (v-v')⟫_ℂ‖ + ‖⟪(T-U) u',v⟫_ℂ‖ := by
  rw [map_smul,inner_smul_left,inner_smul_right,norm_mul,norm_mul,Complex.norm_conj,
    Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr he.le),
    ← mul_assoc,← mul_assoc, mul_inv_cancel₀ he.ne',one_mul,one_mul]
  have hid : ⟪T u,v⟫_ℂ - ⟪U u',v'⟫_ℂ =
      (⟪T (u-u'),v⟫_ℂ + ⟪U u',v-v'⟫_ℂ) + ⟪(T-U) u',v⟫_ℂ := by
    rw [map_sub,ContinuousLinearMap.sub_apply,inner_sub_left,inner_sub_left,inner_sub_right]
    abel
  rw [hid]
  exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)

structure PairCosts (h : s.Room w) (π : ℕ → H →L[ℝ] RealTorusL2)
    (k : ℕ) (z z' : ℕ → Ω) (a : Contact (ℕ → Ω) β) (ht : 0 < t)
    (κ r P : ℝ) (d : H) (p : PT) where
  C : ℝ
  F : ℕ → ℝ
  ε : ℝ
  positive : 0 < ε
  left : EndpointColumn s k (fun i => h.activeZone i z ∪ h.activeZone i z') (column a z' ht p.2) p.2 κ r C F
  right : EndpointColumn s k (fun i => h.activeZone i z ∪ h.activeZone i z') (column a z ht p.1) p.1 κ r C F
  left_change : EndpointColumn s k (fun i => h.activeZone i z ∪ h.activeZone i z')
    (((ε⁻¹:ℝ):ℂ) • (column a z ht p.2 - column a z' ht p.2)) p.2 κ r C F
  right_change : EndpointColumn s k (fun i => h.activeZone i z ∪ h.activeZone i z')
    (((ε⁻¹:ℝ):ℂ) • (column a z ht p.1 - column a z' ht p.1)) p.1 κ r C F
  cost : (a.base^2)⁻¹ *
    (ε * h.weighted_fee π k z d κ r p.2 C F + ε * h.weighted_fee π k z' d κ r p.2 C F +
      gateSum s k (fun i => h.incidence π i z d - h.incidence π i z' d) κ r p.2 F) ≤ P

private theorem sandwiched_inner (a : Contact (ℕ → Ω) β) (z : ℕ → Ω) (ht : 0 < t)
    (T : Op) (p : PT) :
    physicalHeatSmoothedKernel ht (sandwiched a z T) p =
      ((a.base^2)⁻¹:ℝ) * ⟪column a z ht p.1,T (column a z ht p.2)⟫_ℂ := by
  rw [physicalHeatSmoothedKernel,sandwiched,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,inner_smul_right,
    ← Shot.green_symm]
  rfl

variable {h π}
theorem PairCosts.diff {z' : ℕ → Ω} {Y : ℝ} {p : PT}
    (q : h.PairCosts π k z z' a ht κ r Y d p)
    (hz : h.Expresses π k z) (hz' : h.Expresses π k z')
    (hκ : 0 ≤ κ) (hr : 0 < r) :
    ‖physicalHeatSmoothedKernel ht (sandwiched a z (h.jointRate π k z d) -
      sandwiched a z' (h.jointRate π k z' d)) p‖ ≤ Y := by
  have he (T U : Op) : physicalHeatSmoothedKernel ht (T-U) p =
      physicalHeatSmoothedKernel ht T p - physicalHeatSmoothedKernel ht U p := by
    rw [physicalHeatSmoothedKernel,ContinuousLinearMap.sub_apply,inner_sub_right]
    rfl
  rw [he,sandwiched_inner,sandwiched_inner,← mul_sub,norm_mul,
    Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  conv_lhs =>
    rhs
    rw [← Complex.norm_conj,map_sub,inner_conj_symm,inner_conj_symm]
  refine le_trans ?_ q.cost
  refine mul_le_mul_of_nonneg_left ((pair_norm q.positive).trans ?_) (by positivity)
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (hz.action d hκ hr
      (q.left_change.shrink (fun _ => Set.subset_union_left))
      (q.right.shrink (fun _ => Set.subset_union_left))) q.positive.le)
    (mul_le_mul_of_nonneg_left (hz'.action d hκ hr
      (q.left.shrink (fun _ => Set.subset_union_right))
      (q.right_change.shrink (fun _ => Set.subset_union_right))) q.positive.le))
    (hz.difference hz' d hκ hr q.left q.right)

end Room
end Gauge
end Critical.Shield.Method.Vary
