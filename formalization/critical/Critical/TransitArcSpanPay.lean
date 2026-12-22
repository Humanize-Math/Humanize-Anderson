import Critical.TransitArcLegOuterLocal
import Critical.TransitArcSpanSandwich
import Critical.TransitArcLegTailPlain


noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 240000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcSpanPaySeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2

open Shield Shield.Alarm Shield.Alarm.Mass Shield.Alarm.OffBall Seed ProbabilityTheory
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {F G : (ℕ → Ω) → E₀} {t w A B K D κ R : ℝ} {b : Seed.Cover w}
local notation "ν₀" => Seed.product P

open Tangent.Even Trajectory.FirstContact.Outer.Modulation
local notation "μ₀" => (Seed.product P : Measure (ℕ → Ω))
variable {f : Fin b.n → (ℕ → Ω) → E₀}

open RealAxis
variable {a₀ : HeatSymbol} {a L : Coordinates.Kinetic} {s η σ N Z : ℝ}
  {p : Seed.Cover (Real.sqrt t)} {d : Modes.Sample (ℕ → Ω)} {Q : (ℕ → Ω) → Op}

variable {i j : Fin b.n} {r : ℝ} {hr : 0 < r}

local notation "μ₂" => (Measure.prod μ₀ μ₀)

open Shield.Method
open scoped ScoreNoise
variable {S : Set UnitTorus}
local notation "vol₀" => (volume : Measure UnitTorus)

variable {T : localNoise univ → Op}

open Tangent.Even.Pieces

variable [StandardBorelSpace Ω] {x y : UnitTorus}

variable {C α ξ M : ℝ}


open Shield.Alarm.OffBall.Source
variable {γ : ℝ} {p₀ q₀ : UnitTorus}


variable {β δ ρ : ℝ} {a' a₀' : Coordinates.Kinetic}


omit [StandardBorelSpace Ω] in
theorem span_delta {u v : ℕ → Ω} (ht : 0 < t) (hu : t ≤ 1) (ha : ‖a‖ ≤ 1/8)
    (h : t*‖physicalHeatSmoothedKernel hr (reaction d t a u) (x,y) -
      physicalHeatSmoothedKernel hr (reaction d t a v) (x,y)‖ ≤ B) :
    ‖physicalHeatSmoothedKernel hr (twinGap (centeredColumn d t a ha) (u,v)) (x,y)‖ ≤ 2*B/t^2 := by
  let L : Op →L[ℂ] ℂ := (innerSL ℂ (physicalHeatVector hr x)).comp
    (ContinuousLinearMap.apply ℂ E₀ (physicalHeatVector hr y))
  change ‖L ((refSum t a 0:ℂ) • (reaction d t a u-greenColumn t a ha) -
    (refSum t a 0:ℂ) • (reaction d t a v-greenColumn t a ha))‖ ≤ _
  obtain ⟨hp,hp'⟩ := shape_zero ht hu ha
  rw [← smul_sub,sub_sub_sub_cancel_right,map_smul,map_sub,norm_smul,Complex.norm_real,
    Real.norm_of_nonneg hp.le,le_div_iff₀ (sq_pos_of_pos ht)]
  change t*‖L (reaction d t a u)-L (reaction d t a v)‖ ≤ B at h
  refine le_trans (le_of_eq ?_) (mul_le_mul hp' h (by positivity) (by norm_num))
  ring

theorem span_fee (hw : 0 < w) (ht : w^2 = t) (hn : 1 ≤ N) (hc : 2 ≤ C)
    (_hB : 0 ≤ B) (hN : 4096*(2*B) ≤ Real.sqrt N) (hk : 2*α ≤ κ) (hR : 0 ≤ R) :
    2*(B*Real.exp (-κ*(R/w)))/t^2 ≤
      t*(Real.sqrt N)⁻¹/blockScale w*(N^C*Real.exp (-(2*α)*(R/w))+w^8)/N := by
  have hp := zero_lt_one.trans_le hn
  have hu : N*N ≤ N^C := by
    simpa [sq] using Real.rpow_le_rpow_of_exponent_le hn hc
  have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hk) (div_nonneg hR hw.le))
  have h₀ : 0 < t := ht ▸ sq_pos_of_pos hw
  have hg : 0 ≤ t*(Real.sqrt N)⁻¹/blockScale w := by unfold blockScale; positivity
  rw [← mul_assoc,mul_div_right_comm]
  refine (mul_le_mul_of_nonneg_right (tail_amplitude hw ht hn hN) (Real.exp_pos _).le).trans ?_
  rw [le_div_iff₀ hp,mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hg
  rw [← mul_assoc,mul_right_comm N]
  exact le_add_of_le_of_nonneg (mul_le_mul hu he (Real.exp_pos _).le (by positivity)) (by positivity)

theorem span_column (hw : 0 < w) (ht : w^2 = t) (ht' : t ≤ 1) (ha : ‖a‖ ≤ 1/8)
    (hn : 1 ≤ N) (hc : 2 ≤ C) (hB : 0 ≤ B) (hN : 4096*(2*B) ≤ Real.sqrt N)
    (hk : 2*α ≤ κ)
    (hs : ∀ i j, EntryPrice μ₀ hr (centeredColumn d t a ha) i j
      (t*(Real.sqrt N)⁻¹/blockScale w*N^(ξ/256)))
    (hl : ∀ i : UnitTorus, ∀ R, legLimit (ξ/4) N*w ≤ R →
       ∀ᵐ v ∂Twin.law μ₀ (rawInfo W (Metric.closedBall i (R/4))).le,
       ∀ z, t*‖physicalHeatSmoothedKernel hr (reaction d t a v.1) (i,z) -
         physicalHeatSmoothedKernel hr (reaction d t a v.2) (i,z)‖ ≤ B*Real.exp (-κ*(R/w))) :
    SingleColumn W hr (centeredColumn d t a ha) w (t*(Real.sqrt N)⁻¹) N ξ C α := by
  refine ⟨hs,?_⟩
  intro i R hR z _
  have hn' := zero_lt_one.trans_le hn
  have ht₀ : 0 < t := ht ▸ sq_pos_of_pos hw
  have hp : 0 ≤ R := le_trans (by unfold legLimit; positivity) hR
  have hm := Twin.difference (hs i z) (by decide) (rawInfo W (Metric.closedBall i (R/4))).le
  let L := t*(Real.sqrt N)⁻¹/blockScale w*(N^C*Real.exp (-(2*α)*(R/w))+w^8)/N
  have hpos : 0 ≤ L := by unfold L blockScale; positivity
  have h₀ : Bound (Twin.law μ₀ (rawInfo W (Metric.closedBall i (R/4))).le) 4 (fun _ => L) L :=
    Bound.constant (show ‖L‖ ≤ L from (Real.norm_of_nonneg hpos).le)
  apply h₀.major
  · simp only [EntryPrice,twinGap,physicalHeatSmoothedKernel,ContinuousLinearMap.sub_apply,
      inner_sub_right] at hm ⊢
    exact hm.measured
  filter_upwards [hl i R hR] with v hv
  rw [Real.norm_of_nonneg hpos]
  exact (span_delta ht₀ ht' ha (hv z)).trans (span_fee hw ht hn hc hB hN hk hp)

end Critical.LinearFlow.Meter
