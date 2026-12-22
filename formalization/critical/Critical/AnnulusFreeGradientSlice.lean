import Critical.AnnulusFreeGradientSparse
import Critical.AnnulusFreeGradientVolume
import Critical.AnnulusFreeGradientPairFee

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace ContinuousMap
local instance gradientSliceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 620000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Room
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {i k : ℕ} (h : s.Room w)
  {z : ℕ → Ω} {r b C : ℝ}
local notation "ν" => (volume : Measure UnitTorus)


open Spatial.Fourth Tangent.FreeSum
local notation "V" => UnitTorusL2
variable {κ t U T : ℝ} {a : Contact (ℕ → Ω) β} {ht : 0 < t} {z' : ℕ → Ω}

def densityPrice (hk : 0 < κ) (C : ℝ) :=
  Real.exp (24*κ) * decayVolume (mul_pos (by norm_num : (0:ℝ) < 24) hk) * (512*(1+C)*4^4)

theorem densityPrice_nonneg (hk : 0 < κ) (hc : 0 ≤ C) :
    0 ≤ densityPrice hk C := by
  have hh := decayVolume_nn (mul_pos (by norm_num : (0:ℝ) < 24) hk)
  unfold densityPrice
  positivity

theorem union_volume (hj : k ≤ s.grid.k) (hr : 0 < r) (hu : r ≤ 1/2)
    (hb : 1 ≤ b) (hc : 0 ≤ C) (ha : ThinPrefix s.grid (fun i => h.frozenMask i z) k (b+2) C) (ha' : ThinPrefix s.grid (fun i => h.frozenMask i z') k (b+2) C)
    (hk : 0 < κ) (i : ℕ) (x : UnitTorus) :
    activeVolume (h.activeZone i z ∪ h.activeZone i z') κ r x ≤
      densityPrice hk C * (visibleRadius s k i r b)^4 := by
  have he := (h.zone_meas i z).union (h.zone_meas i z')
  let B₀ := 512*(1+C)*4^4*(visibleRadius s k i r b)^4
  have hp (y : UnitTorus) :
      (ν).real ((h.activeZone i z ∪ h.activeZone i z') ∩ Metric.ball y r) ≤ B₀ := by
    rw [Set.union_inter_distrib_right]
    refine ((measureReal_union_le _ _).trans (add_le_add (h.sparse_count hj hr hu hb hc ha i y)
      (h.sparse_count hj hr hu hb hc ha' i y))).trans_eq ?_
    unfold B₀
    ring
  exact (averaged_volume (by positivity : 0 < 24*κ) hr hu he hp x).trans_eq
    (by unfold B₀ densityPrice; ring)

def sparsePrice (s : Gauge W φ m B A) (k : ℕ) (hk : 0 < κ) (r b C T : ℝ) (i : ℕ) :=
  Real.sqrt (densityPrice hk C * (visibleRadius s k i r b)^4) * Real.sqrt T

theorem sqrt_sparsePrice (hk : 0 < κ) (hr : 0 < r) (hb : 1 ≤ b) (hc : 0 ≤ C) :
    Real.sqrt (sparsePrice s k hk r b C T i) =
      Real.sqrt (Real.sqrt (densityPrice hk C) * Real.sqrt T) * visibleRadius s k i r b := by
  have hp := densityPrice_nonneg hk hc
  have hg := visible_positive (s:=s) (k:=k) (i:=i) hr (zero_lt_one.trans_le hb)
  unfold sparsePrice
  rw [Real.sqrt_mul hp,show (visibleRadius s k i r b)^4 =
    ((visibleRadius s k i r b)^2)^2 by ring,Real.sqrt_sq (sq_nonneg _),mul_right_comm,
    Real.sqrt_mul (by positivity),Real.sqrt_sq hg.le]

structure HeatedColumn (s : Gauge W φ m B A) (k : ℕ) (u : V) (x : UnitTorus)
    (κ r U T : ℝ) : Prop where
  plain : Cost (weightedColumn κ r x u) U
  early : ∀ i < k, let f := fun y => ‖weightedColumn (2*κ) r x (gradientHeat s i u) y‖^8;
    Integrable f ν ∧ (∫ y, f y ∂ν) ≤ T

theorem charged_column (hj : k ≤ s.grid.k) (hr : 0 < r) (hu : r ≤ 1/2)
    (hb : 1 ≤ b) (hc : 0 ≤ C) (ha : ThinPrefix s.grid (fun i => h.frozenMask i z) k (b+2) C) (ha' : ThinPrefix s.grid (fun i => h.frozenMask i z') k (b+2) C)
    (hk : 0 < κ) {u : V} {x : UnitTorus} (hcol : HeatedColumn s k u x κ r U T) :
    EndpointColumn s k (fun i => h.activeZone i z ∪ h.activeZone i z')
      u x κ r U (sparsePrice s k hk r b C T) := by
  refine ⟨hcol.plain,fun i hi => ?_⟩
  exact ActiveCost.of_eighth ((h.zone_meas i z).union (h.zone_meas i z'))
    (hcol.early i hi).1 (hcol.early i hi).2 (h.union_volume hj hr hu hb hc ha ha' hk i x)

theorem charged_columns (hj : k ≤ s.grid.k) (hr : 0 < r) (hu : r ≤ 1/2)
    (hb : 1 ≤ b) (hc : 0 ≤ C) (ha : ThinPrefix s.grid (fun i => h.frozenMask i z) k (b+2) C)
    (hk : 0 < κ) (hcol : ∀ x, HeatedColumn s k (column a z ht x) x (4*κ) r U T) :
    h.ColumnPrices a k z ht κ r U (sparsePrice s k (by positivity : 0 < 4*κ) r b C T) := by
  refine ⟨fun x => (hcol x).plain,fun i hi x => ?_⟩
  exact ((h.charged_column hj hr hu hb hc ha ha (by positivity) (hcol x)).previous i hi).mono
    Set.subset_union_left

end Gauge.Room
end Critical.Shield.Method.Vary
