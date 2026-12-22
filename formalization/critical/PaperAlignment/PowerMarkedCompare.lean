import PaperAlignment.PowerMarkedTwin
import Critical.AnnulusFreeGradientNeighbour
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance markedCompareFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance markedCompareSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance markedCompareBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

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

open private pair_norm from Critical.AnnulusFreeGradientDifference
structure MatchedCosts (h : s.Room w) (π : ℕ → H →L[ℝ] RealTorusL2)
    (k : ℕ) (z z' : ℕ → Ω) (a : Contact (ℕ → Ω) β)
    (κ r P : ℝ) (d : H) (p : PT) where
  C : ℝ
  F : ℕ → ℝ
  ε : ℝ
  positive : 0 < ε
  left : EndpointColumn s k (fun i => h.activeZone i z ∪ h.activeZone i z') (markedColumn a z' p.2) p.2 κ r C F
  right : EndpointColumn s k (fun i => h.activeZone i z ∪ h.activeZone i z') (markedColumn a z p.1) p.1 κ r C F
  left_change : EndpointColumn s k (fun i => h.activeZone i z ∪ h.activeZone i z')
    (((ε⁻¹:ℝ):ℂ) • (markedColumn a z p.2 - markedColumn a z' p.2)) p.2 κ r C F
  right_change : EndpointColumn s k (fun i => h.activeZone i z ∪ h.activeZone i z')
    (((ε⁻¹:ℝ):ℂ) • (markedColumn a z p.1 - markedColumn a z' p.1)) p.1 κ r C F
  cost : (a.base^2)⁻¹ *
    (ε * h.weighted_fee π k z d κ r p.2 C F + ε * h.weighted_fee π k z' d κ r p.2 C F +
      gateSum s k (fun i => h.incidence π i z d - h.incidence π i z' d) κ r p.2 F) ≤ P
variable {h π}
theorem MatchedCosts.diff {z' : ℕ → Ω} {Y : ℝ} {p : PT}
    (q : h.MatchedCosts π k z z' a κ r Y d p)
    (hz : h.Expresses π k z) (hz' : h.Expresses π k z')
    (hκ : 0 ≤ κ) (hr : 0 < r) :
    ‖markedDensity a z (h.jointRate π k z d) p - markedDensity a z' (h.jointRate π k z' d) p‖ ≤ Y := by
  rw [markedDensity,markedDensity,← mul_sub,norm_mul,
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
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace ContinuousMap
local instance markedCompareHotFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local notation "r₀" => Real.sqrt (s.grid.t (i+1))

open Spatial.Fourth Tangent.FreeSum
local notation "V" => UnitTorusL2
variable {κ t U T : ℝ} {a : Contact (ℕ → Ω) β} {ht : 0 < t} {z' : ℕ → Ω}

open Tangent.Cylindrical Tangent.Cylindrical.Channel Tangent.Cylindrical.Local Metric
variable {n : ℕ} {R L : ℝ}

variable {G : ℝ}

variable {ε Y : ℝ} {p : UnitTorus × UnitTorus}

theorem heated_matched (hj : k ≤ s.grid.k) (hr : 0 < r) (hu : r ≤ 1/2)
    (hb : 1 ≤ b) (hb' : (k : ℝ) ≤ b) (hc : 0 ≤ C) (ht' : Real.sqrt (s.grid.t k) ≤ 2*r)
    (hk : 0 < κ) (hG : 0 ≤ G) (hε : Real.exp (-κ*(R/r)) ≤ ε)
    (hz : h.EnergyBound (coord n) k G z) (hz' : h.EnergyBound (coord n) k G z')
    (ha : ThinPrefix s.grid (fun i => h.frozenMask i z) k (b+2) C)
    (ha' : ThinPrefix s.grid (fun i => h.frozenMask i z') k (b+2) C)
    (hcol : ∀ x, HeatedColumn s k (markedColumn a z x) x κ r U T)
    (hcol' : ∀ x, HeatedColumn s k (markedColumn a z' x) x κ r U T)
    (hchange : ∀ x ∈ ({p.1,p.2} : Set UnitTorus), HeatedColumn s k
      (((ε⁻¹:ℝ):ℂ) • (markedColumn a z x - markedColumn a z' x)) x κ r U T)
    {d : Directions n} (hd : h.gradientNearby n k z z' d p.2 (ε*G) R)
    (hP : (a.base^2)⁻¹ * (5*ε * plainPrice q.setup hk r C T U w.2.1.2.1 G) ≤ Y) :
    Nonempty (h.MatchedCosts (coord n) k z z' a κ r (Y*‖d‖) d p) := by
  have he := (Real.exp_pos _).trans_le hε
  refine ⟨⟨U,sparsePrice s k hk r b C T,ε,he,
    h.charged_column hj hr hu hb hc ha ha' hk (hcol' p.2),
    h.charged_column hj hr hu hb hc ha ha' hk (hcol p.1),
    h.charged_column hj hr hu hb hc ha ha' hk (hchange p.2 (by simp)),
    h.charged_column hj hr hu hb hc ha ha' hk (hchange p.1 (by simp)),?_⟩⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hP (norm_nonneg _))
  rw [mul_assoc (a.base^2)⁻¹]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h₁ := h.normalized_fee (T:=T) (U:=U) hj hr hb hb' hc ht' hk hG hz d p.2
  have h₂ := h.normalized_fee (T:=T) (U:=U) hj hr hb hb' hc ht' hk hG hz' d p.2
  have h₃ := h.comparison_fee (T:=T) hj hr hb hb' hc ht' hk hG hε hz hz' hd U
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₁ he.le)
    (mul_le_mul_of_nonneg_left h₂ he.le)) h₃).trans_eq ?_
  ring

end Gauge.Room
end Critical.Shield.Method.Vary


