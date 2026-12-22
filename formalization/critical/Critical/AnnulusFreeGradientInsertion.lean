import Critical.AnnulusFreeGradientEighth
import Critical.SpatialFourthGaussian
import Critical.SpatialFourthComponents
import Critical.AnnulusFreeGradientWeight

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance gradientInsertionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance gradientInsertionSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance gradientInsertionBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {π : ℕ → H →L[ℝ] RealTorusL2} {θ : ℕ → ℝ} {a : ℕ → ℕ → Ω} {z : ℕ → Ω}
  {D : Operator} {d : H}

variable (π : ℕ → H →L[ℝ] RealTorusL2)

open Spatial.Fourth
local notation "V" => UnitTorusL2
def gradientHeat (s : Gauge W φ m B A) (i : ℕ) :=
  Sync.heat (s.grid.pos (i+1)) s.rolling_good.2.1.1
local notation "fee" => fun i => q.setup.M / (s.grid.t (i+1))

def activeZone (i : ℕ) (z : ℕ → Ω) : Set UnitTorus := {x | h.frozenMask i z x ≠ 0}

theorem incidence_support (i : ℕ) (z : ℕ → Ω) (d : H) (x : UnitTorus)
    (hx : x ∉ h.activeZone i z) : h.incidence π i z d x = 0 :=
  h.incidence_silent π i z d x (by simpa [activeZone] using hx)

theorem weighted_update {E : Set UnitTorus} {κ r C : ℝ} {x y : UnitTorus} {u v : V}
    (hk : 0 ≤ κ) (hr : 0 < r) (i : ℕ)
    (hu : ActiveCost E (gradientHeat s i u) x κ r C)
    (hv : ActiveCost E (gradientHeat s i v) y κ r C)
    (Q : C(UnitTorus, ℝ)) (hQ : ∀ z, z ∉ E → Q z = 0) :
    ‖⟪s.update i Q u,v⟫_ℂ‖ ≤
      ((fee) i * weightedEnergy κ r x Q * Real.sqrt C) * Real.exp (-(2*κ)*(dist x y/r)) := by
  let T := gradientHeat s i
  have hp := div_nonneg q.setup.nonneg (s.grid.pos (i+1)).le
  change ‖⟪(((fee) i:ℝ):ℂ) • T.adjoint (perturbing Q (T u)),v⟫_ℂ‖ ≤ _
  rw [inner_smul_left,ContinuousLinearMap.adjoint_inner_left,norm_mul,Complex.norm_conj,
    Complex.norm_real,Real.norm_of_nonneg hp,mul_assoc,mul_assoc]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (active_insertion hk hr hu hv Q hQ) hp

theorem frozen_series {k : ℕ} (hk : k ≤ s.grid.k) :
    ∀ᵐ z ∂ν₀, h.frozenGood k z → ∀ d : H,
      h.frozenNoise π k z d = perturbing (h.seedSheet π d) +
        ∑ i ∈ Finset.range k, s.update i (h.incidence π i z d) := by
  have hh (i : ℕ) : ∀ᵐ z ∂ν₀, i < k → h.FrozenClean i z → ∀ d : H,
      h.frozenNoise π (i+1) z d = h.frozenNoise π i z d + s.update i (h.incidence π i z d) := by
    by_cases hi : i < k
    · exact (h.incidence_step π (hi.trans_le hk)).mono fun _ he _ => he
    · exact .of_forall fun _ hi' => (hi hi').elim
  filter_upwards [ae_all_iff.mpr hh,h.seedSheet_version π] with z hz hs
  intro hg d
  have he (l : ℕ) (hl : l ≤ k) :
      h.frozenNoise π l z d = perturbing (h.seedSheet π d) +
        ∑ i ∈ Finset.range l, s.update i (h.incidence π i z d) := by
    induction l with
    | zero => rw [Finset.sum_range_zero,add_zero,hs hg.1 d]
    | succ i ih =>
      rw [hz i hl (hg.2 i hl) d,ih (Nat.le_of_succ_le hl),Finset.sum_range_succ,add_assoc]
  exact he k le_rfl

def weighted_fee (k : ℕ) (z : ℕ → Ω) (d : H) (κ r : ℝ) (x : UnitTorus)
    (C : ℝ) (F : ℕ → ℝ) :=
  weightedEnergy κ r x (h.seedSheet π d) * Real.sqrt C +
    ∑ i ∈ Finset.range k, (fee) i * weightedEnergy κ r x (h.incidence π i z d) * Real.sqrt (F i)

theorem weighted_noise {k : ℕ} (hk : k ≤ s.grid.k) :
    ∀ᵐ z ∂ν₀, h.frozenGood k z → ∀ d : H, ∀ {κ r C : ℝ} {F : ℕ → ℝ}
      {x y : UnitTorus} {u v : V}, 0 ≤ κ → 0 < r →
      Cost (weightedColumn κ r x u) C → Cost (weightedColumn κ r y v) C →
      (∀ i < k, ActiveCost (h.activeZone i z) (gradientHeat s i u) x κ r (F i)) →
      (∀ i < k, ActiveCost (h.activeZone i z) (gradientHeat s i v) y κ r (F i)) →
      ‖⟪h.frozenNoise π k z d u, v⟫_ℂ‖ ≤
        h.weighted_fee π k z d κ r x C F * Real.exp (-(2*κ)*(dist x y/r)) := by
  filter_upwards [h.frozen_series π hk] with z hz
  intro he d κ r C F x y u v hκ hr hu hv hu' hv'
  rw [hz he d,ContinuousLinearMap.add_apply,ContinuousLinearMap.sum_apply,inner_add_left,
    sum_inner,weighted_fee,add_mul,Finset.sum_mul]
  refine (norm_add_le _ _).trans (add_le_add (weighted_insertion hκ hr hu hv _) ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  have hil := Finset.mem_range.mp hi
  exact weighted_update hκ hr i (hu' i hil) (hv' i hil) _ (h.incidence_support π i z d)

end Room
end Gauge
end Critical.Shield.Method.Vary
