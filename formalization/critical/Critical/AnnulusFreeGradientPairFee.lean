import Critical.AnnulusFreeGradientCharges

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance gradientPairFeeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance gradientPairFeeSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance gradientPairFeeBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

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

structure EndpointColumn (s : Gauge W φ m B A) (k : ℕ) (E : ℕ → Set UnitTorus)
    (u : V) (x : UnitTorus)
    (κ r C : ℝ) (F : ℕ → ℝ) : Prop where
  current : Cost (weightedColumn κ r x u) C
  previous : ∀ i < k, ActiveCost (E i) (gradientHeat s i u) x κ r (F i)

theorem EndpointColumn.shrink {E E' : ℕ → Set UnitTorus} {u : V} {x : UnitTorus}
    (hu : EndpointColumn s k E u x κ r C F) (he : ∀ i, E' i ⊆ E i) :
    EndpointColumn s k E' u x κ r C F :=
  ⟨hu.current,fun i hi => (hu.previous i hi).mono (he i)⟩

def gateSum (s : Gauge W φ m B A) (k : ℕ) (D : ℕ → C(UnitTorus,ℝ))
    (κ r : ℝ) (x : UnitTorus) (F : ℕ → ℝ) :=
  ∑ i ∈ Finset.range k, (q.setup.M / s.grid.t (i+1)) * weightedEnergy κ r x (D i) * Real.sqrt (F i)

theorem gateSum_bound {E : ℕ → Set UnitTorus} (D : ℕ → C(UnitTorus,ℝ)) {u v : V} {x y : UnitTorus}
    (hκ : 0 ≤ κ) (hr : 0 < r)
    (hu : EndpointColumn s k E u x κ r C F) (hv : EndpointColumn s k E v y κ r C F)
    (hD : ∀ i, ∀ z, z ∉ E i → D i z = 0) :
    ‖⟪(∑ i ∈ Finset.range k, s.update i (D i)) u,v⟫_ℂ‖ ≤ gateSum s k D κ r x F := by
  rw [ContinuousLinearMap.sum_apply,sum_inner,gateSum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  have hil := Finset.mem_range.mp hi
  refine (weighted_update hκ hr i (hu.previous i hil) (hv.previous i hil) (D i) (hD i)).trans ?_
  have hp := div_nonneg q.setup.nonneg (s.grid.pos (i+1)).le
  exact mul_le_of_le_one_right
    (mul_nonneg (mul_nonneg hp (Spatial.Fourth.bill_nn _ _ _ _)) (Real.sqrt_nonneg _))
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (by positivity)) (div_nonneg dist_nonneg hr.le)))

def Expresses (k : ℕ) (z : ℕ → Ω) : Prop :=
  ∀ d : H, h.jointRate π k z d = perturbing (h.seedSheet π d) +
    ∑ i ∈ Finset.range k, s.update i (h.incidence π i z d)

theorem expresses_safe (hk : k ≤ s.grid.k) :
    ∀ᵐ z ∂ν₀, z ∈ h.safe k → h.Expresses π k z := by
  filter_upwards [h.frozen_series π hk] with z hz
  intro hs d
  rw [← h.frozenSafe_eq hk] at hs
  rw [← h.frozenNoise_eq π k z]
  exact hz (h.frozenSafe_good hs) d

variable {h π}
theorem Expresses.action (hz : h.Expresses π k z) (d : H)
    {u v : V} {x y : UnitTorus} (hκ : 0 ≤ κ) (hr : 0 < r)
    (hu : EndpointColumn s k (fun i => h.activeZone i z) u x κ r C F) (hv : EndpointColumn s k (fun i => h.activeZone i z) v y κ r C F) :
    ‖⟪h.jointRate π k z d u,v⟫_ℂ‖ ≤ h.weighted_fee π k z d κ r x C F := by
  rw [hz d,ContinuousLinearMap.add_apply,inner_add_left,weighted_fee]
  refine (norm_add_le _ _).trans (add_le_add ?_ (gateSum_bound _ hκ hr hu hv
    (fun i => h.incidence_support π i z d)))
  refine (weighted_insertion hκ hr hu.current hv.current _).trans ?_
  exact mul_le_of_le_one_right (mul_nonneg (Spatial.Fourth.bill_nn _ _ _ _) (Real.sqrt_nonneg _))
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (by positivity)) (div_nonneg dist_nonneg hr.le)))

theorem Expresses.difference {z' : ℕ → Ω}
    (hz : h.Expresses π k z) (hz' : h.Expresses π k z') (d : H)
    {u v : V} {x y : UnitTorus} (hκ : 0 ≤ κ) (hr : 0 < r)
    (hu : EndpointColumn s k (fun i => h.activeZone i z ∪ h.activeZone i z') u x κ r C F) (hv : EndpointColumn s k (fun i => h.activeZone i z ∪ h.activeZone i z') v y κ r C F) :
    ‖⟪(h.jointRate π k z d - h.jointRate π k z' d) u,v⟫_ℂ‖ ≤
      gateSum s k (fun i => h.incidence π i z d - h.incidence π i z' d) κ r x F := by
  rw [hz d,hz' d,add_sub_add_left_eq_sub,← Finset.sum_sub_distrib]
  simpa only [map_sub] using gateSum_bound
    (fun i => h.incidence π i z d - h.incidence π i z' d) hκ hr hu hv (by
      intro i x hx
      rw [ContinuousMap.sub_apply,
        h.incidence_support π i z d x (fun he => hx (Or.inl he)),
        h.incidence_support π i z' d x (fun he => hx (Or.inr he)),sub_zero])

end Room
end Gauge
end Critical.Shield.Method.Vary
