import PaperAlignment.PowerSigmaFace
import PaperAlignment.PowerMarkedApply
import PaperAlignment.PowerMarkedRecords

noncomputable section
namespace Critical.Shield.Method.Vary
variable [HeatRatio]
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance markedCompareFactRatio : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance markedCompareSpaceRatio : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance markedCompareBorelRatio : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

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
structure MatchedCostsRatio (h : s.Room w) (π : ℕ → H →L[ℝ] RealTorusL2)
    (k : ℕ) (z z' : ℕ → Ω) (a : Contact (ℕ → Ω) β)
    (κ r P : ℝ) (d : H) (p : PT) where
  C : ℝ
  F : ℕ → ℝ
  ε : ℝ
  positive : 0 < ε
  left : EndpointColumn s k (fun i => h.activeZone i z ∪ h.activeZone i z') (markedColumnRatio a z' p.2) p.2 κ r C F
  right : EndpointColumn s k (fun i => h.activeZone i z ∪ h.activeZone i z') (markedColumnRatio a z p.1) p.1 κ r C F
  left_change : EndpointColumn s k (fun i => h.activeZone i z ∪ h.activeZone i z')
    (((ε⁻¹:ℝ):ℂ) • (markedColumnRatio a z p.2 - markedColumnRatio a z' p.2)) p.2 κ r C F
  right_change : EndpointColumn s k (fun i => h.activeZone i z ∪ h.activeZone i z')
    (((ε⁻¹:ℝ):ℂ) • (markedColumnRatio a z p.1 - markedColumnRatio a z' p.1)) p.1 κ r C F
  cost : (a.base^2)⁻¹ *
    (ε * h.weighted_fee π k z d κ r p.2 C F + ε * h.weighted_fee π k z' d κ r p.2 C F +
      gateSum s k (fun i => h.incidence π i z d - h.incidence π i z' d) κ r p.2 F) ≤ P
variable {h π}
theorem MatchedCostsRatio.diff {z' : ℕ → Ω} {Y : ℝ} {p : PT}
    (q : h.MatchedCostsRatio π k z z' a κ r Y d p)
    (hz : h.Expresses π k z) (hz' : h.Expresses π k z')
    (hκ : 0 ≤ κ) (hr : 0 < r) :
    ‖markedDensityRatio a z (h.jointRate π k z d) p - markedDensityRatio a z' (h.jointRate π k z' d) p‖ ≤ Y := by
  rw [markedDensityRatio,markedDensityRatio,← mul_sub,norm_mul,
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
end
noncomputable section
namespace Critical.Shield.Method.Vary
variable [HeatRatio]
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace ContinuousMap
local instance markedCompareHotFactRatio : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem heated_matchedRatio (hj : k ≤ s.grid.k) (hr : 0 < r) (hu : r ≤ 1/2)
    (hb : 1 ≤ b) (hb' : (k : ℝ) ≤ b) (hc : 0 ≤ C) (ht' : Real.sqrt (s.grid.t k) ≤ 2*r)
    (hk : 0 < κ) (hG : 0 ≤ G) (hε : Real.exp (-κ*(R/r)) ≤ ε)
    (hz : h.EnergyBound (coord n) k G z) (hz' : h.EnergyBound (coord n) k G z')
    (ha : ThinPrefix s.grid (fun i => h.frozenMask i z) k (b+2) C)
    (ha' : ThinPrefix s.grid (fun i => h.frozenMask i z') k (b+2) C)
    (hcol : ∀ x, HeatedColumn s k (markedColumnRatio a z x) x κ r U T)
    (hcol' : ∀ x, HeatedColumn s k (markedColumnRatio a z' x) x κ r U T)
    (hchange : ∀ x ∈ ({p.1,p.2} : Set UnitTorus), HeatedColumn s k
      (((ε⁻¹:ℝ):ℂ) • (markedColumnRatio a z x - markedColumnRatio a z' x)) x κ r U T)
    {d : Directions n} (hd : h.gradientNearby n k z z' d p.2 (ε*G) R)
    (hP : (a.base^2)⁻¹ * (5*ε * plainPrice q.setup hk r C T U w.2.1.2.1 G) ≤ Y) :
    Nonempty (h.MatchedCostsRatio (coord n) k z z' a κ r (Y*‖d‖) d p) := by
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
end

noncomputable section
namespace Critical.Shield.Method.Vary
variable [HeatRatio]
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace ContinuousMap
local instance markedTariffFactRatio : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2100000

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

structure PairedColumnRatio (a : Contact (ℕ → Ω) β) (z : ℕ → Ω) (κ r G N : ℝ) : Prop where
  high : ∀ x, ScaledEighth (markedColumnRatio a z x) x (4*κ) r G
  higher : ∀ x, ScaledSixteenth (markedColumnRatio a z x) x 0 r N
  tail : ∀ x, ‖weightedColumn (16*κ) r x (markedColumnRatio a z x)‖ ≤ N

open Shot
theorem paired_marked_priceRatio (hj : k ≤ s.grid.k) (hr : 0 < r) (hu : r ≤ 1/2) (ha : a.S = r^2)
    (hb : 1 ≤ b) (hb' : (k : ℝ) ≤ b) (hc : 0 ≤ C) (ht' : Real.sqrt (s.grid.t k) ≤ 2*r)
    (hk : 0 < κ) (hg : 0 ≤ w.2.1.2.1) (hG : 1 ≤ G)
    (hn : 2 ≤ N) (hm : N ≤ U) (hε : Real.exp (-(κ/8)*(R/r)) ≤ 1/U^12)
    (hz : h.EnergyBound (coord n) k (w.2.1.2.1*G) z)
    (hz' : h.EnergyBound (coord n) k (w.2.1.2.1*G) z')
    (h₁ : ThinPrefix s.grid (fun i => h.frozenMask i z) k (b+2) C)
    (h₂ : ThinPrefix s.grid (fun i => h.frozenMask i z') k (b+2) C)
    (hu₁ : h.Expresses (coord n) k z) (hu₂ : h.Expresses (coord n) k z')
    (hcol : PairedColumnRatio a z κ r G N) (hcol' : PairedColumnRatio a z' κ r G N)
    (hx : ∀ x ∈ ({p.1,p.2} : Set UnitTorus),
      ‖markedColumnRatio a z x-markedColumnRatio a z' x‖ ≤ 1/U^220)
    {d : Directions n} (hd : h.gradientNearby n k z z' d p.2 ((1/U^12)*(w.2.1.2.1*G)) R)
    (hp : columnAllowanceWide q.setup (by positivity : 0 < κ/8) C G G 0 ≤ G^3) :
    ‖markedJumpRatio a z (h.jointRate (coord n) k z d) p -
      markedJumpRatio a z' (h.jointRate (coord n) k z' d) p‖ ≤
      5*(1/U^12)*(w.2.1.2.1*G^3)*‖d‖ := by
  have hN : 0 ≤ N := by linarith only [hn]
  have hU : 0 < U := by linarith only [hm,hn]
  have hnn := zero_le_one.trans hG
  have hk' : 0 < 4*(κ/8) := by positivity
  have h₃ : Real.exp (-(4*(κ/8))*(R/r)) ≤ 1/U^12 := by
    refine le_trans ?_ hε
    have hu : 1 ≤ U^12 := one_le_pow₀ (by linarith only [hn,hm])
    have hv := Real.exp_le_one_iff.mp (hε.trans ((div_le_one (by positivity : 0 < U^12)).mpr hu))
    rw [Real.exp_le_exp]
    linarith only [hv]
  have h₄ (x : UnitTorus) (hx' : x ∈ ({p.1,p.2} : Set UnitTorus)) : HeatedColumn s k
      ((((1/U^12)⁻¹:ℝ):ℂ) • (markedColumnRatio a z x - markedColumnRatio a z' x)) x (4*(κ/8)) r
      (baseMoment hk' r G) (smoothingMoment (4*(κ/8)) r G) := by
    have h₀ := ((hcol.higher x).mono hr hN hm).agreement_unweighted
      ((hcol'.higher x).mono hr hN hm) (hn.trans hm) hr hk.le
      ((hcol.tail x).trans hm) ((hcol'.tail x).trans hm) (hx x hx')
    exact (h₀.relax hr le_rfl zero_le_one hG).heat hj hr ht' hk'
  have hf := dimension_fee_wide q.setup (by positivity : 0 < κ/8) hr hu ha hnn hg hc
    (pow_nonneg hnn 3) hp
  simp only [mul_zero,Real.exp_zero,one_mul] at hf
  let Y := 5*(1/U^12)*(w.2.1.2.1*G^3/r^6)
  obtain ⟨fee⟩ := h.heated_matchedRatio (a:=a) (p:=p) (Y:=Y) hj hr hu hb hb' hc ht' hk'
    (mul_nonneg hg hnn) h₃ hz hz' h₁ h₂
    (fun x => ((hcol.high x).relax hr (show 4*(κ/8) ≤ 4*κ by linarith only [hk])
      hnn le_rfl).heat hj hr ht' hk')
    (fun x => ((hcol'.high x).relax hr (show 4*(κ/8) ≤ 4*κ by linarith only [hk])
      hnn le_rfl).heat hj hr ht' hk') h₄ hd (by
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left hf (by positivity))
  rw [markedJumpRatio,markedJumpRatio,← mul_sub,norm_mul,norm_neg,Complex.norm_real,
    Real.norm_of_nonneg (by have := a.positive; positivity)]
  refine (mul_le_mul_of_nonneg_left (fee.diff hu₁ hu₂ hk'.le hr)
    (pow_nonneg a.positive.le 3)).trans_eq ?_
  unfold Y
  rw [ha]
  field_simp
  <;> ring

end Gauge.Room
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
variable [HeatRatio]
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance markedFactorFactRatio : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 180000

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
set_option Elab.async false
open Shot Alarm.OffBall
variable {η C T t : ℝ} {ζ₀ : Spatial.Deep.Depth}




open Spatial.Quartic

open Board Channel

open Local FreeSum Even Metric
local notation "Atom" => UnitTorus × UnitTorus


open Spatial.Fourth RealAxis.HeatSymbol

variable {θ κ : ℝ}

theorem paired_factorRatio (q : Plan β) :
    ∃ b : ℝ, 0 < b ∧ ∀ {θ : ℝ}, 0 < θ → θ ≤ 1 →
      ∀ᶠ A in atTop, ∀ {P : ProbabilityMeasure Ω}
        {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
        {φ : UnitTorusMollifier} {B : ℝ} {m : Method q.setup}
        {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
        {l : ℕ} (hl : l ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc l),
        Alarm.Thermal.Slender t → ∀ {κ : ℝ}, κ ≤ b → ∀ z,
        PowerArc16 (h.contact hl ht) z (A^(inputPower θ 0)) (ratioConst+1) →
        PairedColumnRatio (h.contact hl ht) z κ (Real.exp t) (gradientSize (A^θ) 1) (A^θ) := by
  obtain ⟨b,C,hb,hC,hw⟩ := marked_radialRatio (Ω:=Ω) q
  obtain ⟨d,hd,hd'⟩ := marked_eighthRatio (Ω:=Ω) q
  refine ⟨min (b/16) d,by positivity,?_⟩
  intro θ hθ hu
  filter_upwards [hd' hθ hu,eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop hθ).eventually (eventually_ge_atTop C)] with A hd' hA hC'
  intro P W φ B m s w h l hl t ht hs κ hk z hz
  have hr := Real.exp_pos t
  have h₁ := hk.trans (min_le_left _ _)
  have he : inputPower θ 0 ≤ θ := by
    unfold inputPower gradientPower
    norm_num
    linarith only [hθ]
  have h₀ : A^(inputPower θ 0) ≤ (A^θ)^8 :=
    (Real.rpow_le_rpow_of_exponent_le hA he).trans
      (le_self_pow₀ (Real.one_le_rpow hA hθ.le) (by decide : (8:ℕ) ≠ 0))
  rw [← (order_power (zero_le_one.trans hA) θ 0).1]
  exact ⟨hd' h hl ht hs (hk.trans (min_le_right _ _)) z hz,
    fun x => marked_sixteenRatio _ z x hr (h.true_arc_time hl ht) hs.1 h₀ hz,
    fun x => (hw h hl ht hs (show 16*κ ≤ b by linarith only [h₁]) z x).trans hC'⟩

structure MatchedSampleRatio (h : s.Room w) {t : ℝ} (y : MarkSite s t) (J : ℕ) (z : ℕ → Ω)
    (K γ c C ξ κ N : ℝ) : Prop where
  feedback : h.FeedbackSample y.bound (y.k+1) J z K γ c C ξ κ N
  profile : PairedColumnRatio (h.contact y.bound y.arc) z κ (Real.exp t) (gradientSize N 1) N
  entire : ∀ (p : Atom) (u : Directions (y.k+1)),
    ‖markedJumpRatio (h.contact y.bound y.arc) z (h.jointRate (coord (y.k+1)) y.k z u) p‖ ≤
      w.2.1.2.1*(gradientSize N 1)^3*‖u‖

end Room
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
variable [HeatRatio]
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance markedRecordsFactRatio : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000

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
set_option Elab.async false
open Shot Alarm.OffBall
variable {η C T t : ℝ} {ζ₀ : Spatial.Deep.Depth}

variable [StandardBorelSpace Ω] [Nonempty Ω]


open Spatial.Quartic

open Board Channel



theorem marked_recordsRatio {u : ℝ} (g : SensorSetup W φ m B K u)
    (hB : 0 < B) (family : Alarm.Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {θ : ℝ}, 0 < θ → θ ≤ 1 →
    ∀ {ρ : ℝ}, 0 < ρ →
    ∃ (n : ℕ) (γ c C κ : ℝ), 0 < γ ∧ 0 < c ∧ 0 ≤ C ∧ 0 < κ ∧ κ ≤ ρ ∧
      0 < m.C ∧ 2*κ*m.C ≤ 1 ∧
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {x : State}
      (h : s.Room (-A,x,0)) {t : ℝ} (y : MarkSite s t),
        t ≤ -β*A → Trajectory.Body.Safe β J A x →
        Through (s.sample x) P (-β*A) R →
        ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-256*(2*(frozenExponent q m.H K*A))) ∧
          ∀ᵐ z ∂(ν₀).restrict (h.safe y.k), z ∉ E →
            h.MatchedSampleRatio y n z K γ c C (max 0 (historyExponent m+22)) κ (A^θ) := by
  obtain ⟨hc,hpow⟩ := Room.power_inputs W φ m hB family
    (ζ₀:=plateDepth (frozenExponent q m.H K)) g.spatial_plus hT hh hδ hβ
  have hK : sensorWidth W φ m B K ≤ m.C := (le_max_right _ _).trans g.width
  have hs : DecisionJets W φ m B := sensor_jets W φ m B
  have hloc := g.localized
  have hfixed := Room.charged_horizon W φ m hB family K hc hT hh hδ hβ hs hK hloc
  have hm : 0 < m.C := by
    refine lt_of_lt_of_le ?_ hK
    unfold sensorWidth
    have hh := (frozen_ritz (W:=W) (φ:=φ) (B:=B) q.setup.pos zero_lt_one K).choose_spec.choose_spec.2.1
    exact div_pos (by positivity) hh
  obtain ⟨l₀,hsc,hin⟩ := (hpow.and
    (all_inward W φ m 2 (by norm_num) family hh hB hδ hβ hT)).exists
  obtain ⟨b₀,hb₀,hmark⟩ := paired_factorRatio (Ω:=Ω) q
  filter_upwards [hin,hfixed,terminal_face16 W φ m hB family K hpow hc hT hh hδ hβ hs hK hloc]
    with R hr₁ hr hr'
  filter_upwards [hr₁,hr,hr'] with J hj₁ hj hj'
  intro θ hθ hu ρ hρ
  obtain ⟨n,γ,c,C,hγ,hc,hC,h⟩ := hj
  obtain ⟨b,hb,hb',hw⟩ := hj' hθ hu n
  let κ := min (min b b₀) ρ
  have hk : 0 < κ := lt_min (lt_min hb hb₀) hρ
  have hk₁ : κ ≤ b := (min_le_left _ _).trans (min_le_left _ _)
  have hk₂ : κ ≤ b₀ := (min_le_left _ _).trans (min_le_right _ _)
  have hκ : 2*κ*m.C ≤ 1 := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hk₁ (by norm_num : (0:ℝ) ≤ 2)) hm.le).trans hb'
  let d := radiusFactor16 φ B
  have hd : 1 ≤ d := le_max_left _ _
  have hd' := zero_lt_one.trans_le hd
  have hlo : 0 < κ/d := by positivity
  have hhi : κ/d ≤ κ := div_le_self hk.le hd
  have hg : Tendsto (fun A => gradientSize A θ) atTop atTop :=
    tendsto_rpow_atTop (show 0 < θ/8/512 by positivity)
  refine ⟨n,γ,c,C,κ,hγ,hc,hC,hk,min_le_right _ _,hm,hκ,?_⟩
  have hξ : 22 ≤ max 0 (historyExponent m+22) :=
    (le_add_of_nonneg_left (historyExponent_nonneg m)).trans (le_max_right _ _)
  filter_upwards [hg.eventually (gradient_allowance_wide q.setup (by positivity : 0 < κ/d/8) C d),
    h,hw,beam_charges16 W φ m B K n hγ hc hC hξ hk hκ hm hθ hu,
    eventually_ge_atTop (64:ℝ),eventually_ge_atTop (1/β),
    hj₁,hmark hθ hu, base_arc16 (hsc J) (inputPower_pos hθ 0) (show 0 < ratioConst+1
      by linarith only [ratio_const_nonneg]),eventually_ge_atTop (2*Real.pi/β)]
    with A hallow he hw hcost hA hb hv hmark' hbase hπ
  intro s x h t y hy hx hf
  let l := y.k
  have hl := y.bound
  have ht := y.arc
  have hface := y.before
  have hlog := hface
  obtain ⟨E,hE,hp,hp'⟩ := he h hl hlog hx hf
  obtain ⟨F,hF,hμ,hz⟩ := hw h hl ht hy hface hx hf
  have hβ : 1 ≤ β*A := by rw [mul_comm];exact (div_le_iff₀ q.beta).mp hb
  obtain ⟨hu₀,_,hu₂,_⟩ := h.mark_scale hl ht hy hface hβ
  have hc' : 0 ≤ frozenExponent q m.H K := by
    rw [frozenExponent_eq]
    linarith only [mul_nonneg (allGain_nn m K) q.setup.loss.pos.le,historyExponent_nonneg m]
  have hv₀ := s.valid hx
  obtain ⟨G,hG,hg,hg'⟩ := hbase h hl ht hy hv₀ (hv _ (s.at_length x) hv₀) hf
  have hs₀ : Alarm.Thermal.Slender t := by
    refine ⟨by linarith only [hu₀],?_⟩
    refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hy) (by positivity)) ?_
    rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
    have hb' := (div_le_iff₀ q.beta).mp hπ
    linarith only [hb',Real.add_one_le_exp (β*A)]
  refine ⟨(E ∪ F) ∪ G,(hE.union hF).union hG,?_,?_⟩
  · let z := plateDepth (frozenExponent q m.H K)
    have h' : (ν₀).real G ≤ Real.exp (-(5*z.val)*A) := hg.trans (Real.exp_le_exp.mpr
      (by linarith only [mul_nonneg (Spatial.Deep.depth_pos z).le s.pos.le]))
    refine (measureReal_union_le _ _).trans ((add_le_add
      ((measureReal_union_le _ _).trans (add_le_add hp hμ)) h').trans ?_)
    have hl : 5 ≤ Real.exp (4*A) := by linarith only [hA,Real.add_one_le_exp (4*A)]
    have he : 256*(frozenExponent q m.H K+12) ≤ z.val := le_max_right _ _
    change 3*Real.exp (-(5*z.val)*A) + Real.exp (-(5*z.val)*A) + Real.exp (-(5*z.val)*A) ≤ _
    rw [show (3:ℝ)*Real.exp (-(5*z.val)*A)+Real.exp (-(5*z.val)*A)+Real.exp (-(5*z.val)*A) =
      5*Real.exp (-(5*z.val)*A) by ring]
    refine (mul_le_mul_of_nonneg_right hl (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [s.pos,mul_le_mul_of_nonneg_right he s.pos.le,mul_nonneg hc' s.pos.le]
  have hh : MeasurableSet (h.safe l) := by
    rw [← (hs h hl).2.1]
    exact h.frozenSafe_meas hl
  let n₀ := l+1
  have hn₀ := Nat.lt_succ_self l
  have hq := hcost h hl (by simp) (pulse_strength hx hA).2 n₀ hn₀
  filter_upwards [ae_restrict_mem hh,ae_restrict_of_ae hq,
    ae_restrict_of_ae (h.resolved_safe n₀ hl),
    ae_restrict_of_ae (h.expresses_safe (coord n₀) hl),
    ae_restrict_of_ae (h.global_markedRatio n₀ hl)] with z hzs hz' hres hformula hall hnot
  have hrows := (hz z (fun h => hnot (.inl (.inr h))) hk hk₁).1
  have hpre := hp' z (fun h => hnot (.inl (.inl h)))
  obtain ⟨h₁,h₂,h₃⟩ := hz' hzs hpre hrows hd (Real.exp_pos _) hu₀ hu₂ (h.first_radius16 hB ht)
  have hcol := hmark' h hl ht hs₀ hk₂ z (hg' z (fun he => hnot (.inr he)))
  have hp := order_power s.pos.le θ n
  refine ⟨⟨hpre,hzs,?_,hres hzs,?_,hformula hzs⟩,hcol,?_⟩
  · rw [← hp.2]
    exact hrows
  · rw [← hp.1]
    exact h₂
  rw [← hp.1]
  rw [← hp.1] at hcol
  have hnn : 0 ≤ gradientSize A θ := by have := s.pos; unfold gradientSize Tangent.FreeSum.localCap; positivity
  have hz₀ : h.MarkedColumnsRatio n₀ l z (h.contact hl ht) (κ/d) (Real.exp t) C (gradientSize A θ) :=
    ⟨h₁,h₂,h₃ _,fun x => (hcol.high x).relax (Real.exp_pos _)
      (by linarith only [hhi] : 4*(κ/d) ≤ 4*κ) hnn le_rfl⟩
  have hx' := pos_of_mul_pos_left (Real.pi_pos.trans_le hx.strength.1)
    (Real.sqrt_nonneg _)
  have hx₀ : 0 ≤ (-A,x,(0:State)).2.1.2.1 := hx'.le
  obtain ⟨hcharge⟩ := hz₀.wide_charges h hl (Real.exp_pos t) hu₀ (h.true_arc_time hl ht)
    (hu₂.trans (le_mul_of_one_le_left (Real.exp_pos t).le (by norm_num))) (h.first_radius16 hB ht)
    hlo hx₀ hC hnn hd'.le hallow
  have h₀ := mul_nonneg hx₀ (pow_nonneg hnn 3)
  have he := hall hzs _ (by positivity : 0 < κ/d/8) (Real.exp_pos t)
    (h.true_arc_time hl ht) h₀ le_rfl hcharge
  intro p u
  exact (he p u).trans (mul_le_of_le_one_right (mul_nonneg h₀ (norm_nonneg _))
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (by positivity)) (by positivity))))

end Room
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
variable [HeatRatio]
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance markedApplyFactRatio : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 4200000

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
variable {z z' : ℕ → Ω}
set_option Elab.async false
variable {k J : ℕ} {C F q₀ ρ I T : ℝ}
open Spatial.Gate

open Spatial.Fourth Tangent.FreeSum
variable {κ r a : ℝ} {i : ℕ}
local notation "τ" => s.grid.t (j+1)
local notation "σ₀" => s.grid.t (i+1)
local notation "r₁" => Real.sqrt (τ)

open Shot Screen.CutHeat Tangent.Cylindrical.Channel
variable {γ c δ θ ξ : ℝ} {n : ℕ} {h}



open Metric Tangent.Cylindrical.Local
variable {G H Z : ℝ}

open Shot.Backheat Board


open Alarm.OffBall.Collar
open private bounded_pair from PaperAlignment.PowerGradientRiesz

local notation "Atom" => UnitTorus × UnitTorus

def ComparedAtRatio (h : s.Room w) {t : ℝ} (y : MarkSite s t) (z z' : ℕ → Ω)
    (κ K₀ χ : ℝ) : Prop :=
  let a := h.contact y.bound y.arc
  let r := Real.exp t
  ∀ (p : Atom) (M : ℝ), 0 ≤ M → dist p.1 p.2 ≤ M*r/8 →
    h.sharedTape y.k z z' p.1 (M*r) →
    ∀ e : ℂ →L[ℝ] ℝ, ‖e‖ ≤ 1 →
      ‖h.markedGradientRatio y.k z a p e - h.markedGradientRatio y.k z' a p e‖ ≤
        w.2.1.2.1*A^χ*Real.exp (-(κ/64*M)) + Real.exp (-K₀*A)

private theorem compare_atRatio {t K₀ χ : ℝ} {y : MarkSite s t}
    (hg : 0 ≤ w.2.1.2.1)
    (he : ∀ (p : Atom) (M : ℝ), 0 ≤ M → dist p.1 p.2 ≤ M*Real.exp t/8 →
      h.sharedTape y.k z z' p.1 (M*Real.exp t) →
      let a := h.contact y.bound y.arc
      ∀ d : Directions (y.k+1),
        ‖markedJumpRatio a z (h.jointRate (coord (y.k+1)) y.k z d) p -
          markedJumpRatio a z' (h.jointRate (coord (y.k+1)) y.k z' d) p‖ ≤
          finalFee κ K₀ A M χ w.2.1.2.1 * ‖d‖) :
    h.ComparedAtRatio y z z' κ K₀ χ := by
  intro p M hm hx hs e hh
  let a := h.contact y.bound y.arc
  have hp := s.pos
  have hnn : 0 ≤ finalFee κ K₀ A M χ w.2.1.2.1 := by unfold finalFee;positivity
  let u := h.markedGradientRatio y.k z a p e - h.markedGradientRatio y.k z' a p e
  apply bounded_pair hnn
  rw [inner_sub_left,marked_pairRatio,marked_pairRatio,← map_sub,
    h.noise_rate y.bound (Nat.lt_succ_self _),h.noise_rate y.bound (Nat.lt_succ_self _) z']
  refine ((e.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hh)).trans ?_
  exact (he p M hm hx hs (firstSlots _ u)).trans
    (mul_le_mul_of_nonneg_left (firstSlots_norm _ _) hnn)

theorem comparison_ratesRatio (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (family : Alarm.Family m)
    (K K₀ : ℝ) (hK : 0 ≤ K₀) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (n : ℕ) {γ c C ξ κ θ χ : ℝ}, 0 < γ → 0 < c → 0 ≤ C →
      22 ≤ ξ → 6*(K₀+2) ≤ ξ-21 → 0 < κ → κ ≤ ρ → 0 < m.C → 2*κ*m.C ≤ 1 →
      0 < θ → θ ≤ 1/64 → 16*θ ≤ χ →
      ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {x : State}
        (h : s.Room (-A,x,0)) {t : ℝ} (y : MarkSite s t), t ≤ -β*A →
        ∀ {J : ℝ}, Trajectory.Body.Safe β J A x →
        ∀ {z z' : ℕ → Ω},
        h.MatchedSampleRatio y n z K γ c C ξ κ (A^θ) →
        h.MatchedSampleRatio y n z' K γ c C ξ κ (A^θ) →
        h.ComparedAtRatio y z z' κ K₀ χ := by
  obtain ⟨D,H,α,hD,hH,hα,hprobe⟩ := close_probes W φ m B family.profiles
  obtain ⟨T,η₀,hT,hη,hwin⟩ := marked_windowRatio W φ m B family.profiles
  refine ⟨min 1 (min η₀ (α/6)),by positivity,?_⟩
  intro n γ c C ξ κ θ χ hγ hc hC hξ hξ' hk hkl hm hκ ht hu hχ
  have hth : κ ≤ 1 := hkl.trans (min_le_left _ _)
  have hth' : κ ≤ η₀ := hkl.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hth'' : 6*κ ≤ α := by
    have := hkl.trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith only [this]
  have hcase := feedback_marked_local W φ m B family K n hγ hc hC hξ hH.le hk hκ hm
  have hv := tendsto_rpow_atTop ht
  have hv' : Tendsto (fun v => gradientSize v 1) atTop atTop :=
    tendsto_rpow_atTop (show (0:ℝ) < 1/8/512 by norm_num)
  filter_upwards [hprobe,hwin,time_range ht hu hχ hK κ,hv.eventually hcase,
    hv.eventually (eventually_ge_atTop (Real.exp (8*D))),
    hv.eventually (eventually_ge_atTop (2*|K| * H)),hv.eventually (eventually_ge_atTop T),
    (hv'.comp hv).eventually (gradient_allowance_wide q.setup (by positivity : 0 < κ/8) C 0),
    cube_allowance hc q.setup.loss.K,eventually_ge_atTop (64:ℝ),
    eventually_ge_atTop (1/β),eventually_ge_atTop (2*Real.pi/β)]
    with A hp hw hr hfb hD' hH' hT' hprice hcube hA hb hπ s x h t y hy J hx z z' a b
  let N := A^θ
  have hN : 2 ≤ N := by unfold N; linarith only [hr.amount]
  have hgr : 1 ≤ gradientSize N 1 := Real.one_le_rpow
    (by linarith only [hN] : 1 ≤ N) (by norm_num : (0:ℝ) ≤ 1/8/512)
  have hg := pulse_strength hx hA
  have hg' := nonneg_of_mul_nonneg_left (zero_le_one.trans hg.2) s.pos
  have hβ : 1 ≤ β*A := by rw [mul_comm];exact (div_le_iff₀ q.beta).mp hb
  obtain ⟨hu₀,he,hu₂,_⟩ := h.mark_scale y.bound y.arc hy y.before hβ
  have hs₀ : Alarm.Thermal.Slender t := by
    refine ⟨by linarith only [hu₀],?_⟩
    refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hy) (by positivity)) ?_
    rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
    have hb' := (div_le_iff₀ q.beta).mp hπ
    linarith only [hb',Real.add_one_le_exp (β*A)]
  apply compare_atRatio hg'
  intro p M hm hx hs a₀ d
  by_cases hN' : farCost κ K₀ A M < N
  · refine (norm_sub_le _ _).trans ((add_le_add (a.entire p d) (b.entire p d)).trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (hr.short hg' hk hN') (norm_nonneg _)
  have hN' := le_of_not_gt hN'
  have ht := Real.exp_pos t
  let R := cropWidth κ K₀ A M (Real.exp t)
  have hf := hr.tests hk hth hth' hth'' hξ' hD' ht hm hN'
  have hh : h.sharedTape y.k z z' p.2 (3*R) :=
    matchOn.shrink hs (by rw [dist_comm];exact (add_le_add hx le_rfl).trans hf.shrink)
  have hclose {j : ℕ} (hj : j < s.grid.k) := hp h y.bound (a:=p.2) (b:=p.2) ht hu₂ hf.size
    (by rw [dist_self];exact div_nonneg hf.positive (by norm_num)) hf.select hh hj
  have ha := hfb hr.small h y.bound (by simp) hg.2 a.feedback b.feedback ht hu₀ hu₂
    hf.positive hf.decay hf.level (hH'.trans hf.probes) hf.ceiling hclose d
  have he' : (y.k:ℝ) ≤ Real.exp (c*A) := by
    refine le_trans ((Nat.cast_le.mpr y.bound).trans s.grid.count) (le_trans ?_ hcube)
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ (by linarith only [hA] : 1 ≤ A) (by decide)) q.setup.loss.pos.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hr.long_fee hg' hg.1 hk hm) (norm_nonneg _))
  refine h.paired_marked_priceRatio y.bound ht hu₀ he
    (Real.one_le_exp_iff.mpr (mul_nonneg hc.le s.pos.le)) he' hC
    (hu₂.trans (le_mul_of_one_le_left ht.le (by norm_num))) hk hg' hgr hN hN' hf.decay
    a.feedback.energy b.feedback.energy a.feedback.tight.thin_band b.feedback.tight.thin_band
    a.feedback.formula b.feedback.formula a.profile b.profile ?_ ha hprice
  intro v hv
  have hv' : dist v p.1 ≤ M*Real.exp t/8 := by
    rcases (show v = p.1 ∨ v = p.2 from hv) with rfl | rfl
    · rw [dist_self];positivity
    · rw [dist_comm];exact hx
  exact hf.test (norm_nonneg _) ((hw h y hs₀ hm hv' hs).trans hT')

end Room
end Gauge
end Critical.Shield.Method.Vary
end
