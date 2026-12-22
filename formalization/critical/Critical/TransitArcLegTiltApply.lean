import Critical.TransitArcLegTiltWindow
import Critical.TransitArcLegTiltOutput
import Critical.TransitArcShapeValue

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 240000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcLegTiltApplySeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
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


variable {ρ : ℝ}


variable {E : ℝ} {c : ℂ}


theorem StripWindow.initial (h : StripWindow C α ξ ρ N) (ht : 0 < t)
    (hu : t ≤ 1) (hπ : 2*Real.pi*Real.sqrt t ≤ 1) (hm : 0 ≤ M) (hq : StronglyMeasurable Q)
    (ha : ‖a‖ ≤ 1/32) (L : Coordinates.Kinetic)
    (d : TailKernel W hr Q (Real.sqrt t) (t*(Real.sqrt N)⁻¹) N M (ξ/2) C α)
    (p : Seed.Cover (Real.sqrt t)) :
    TwinTests W p hr (fun v => stripJet flatLeg t a L * Q v)
      (legLimit ξ N*(‖L‖*(Real.sqrt N)⁻¹)) (legLimit ξ N) ρ := by
  obtain ⟨γ,κ,K,hs,he,hf,hw,hb⟩ := h
  have hh : 0 < legLimit (ξ/2) N := by linarith only [hf.scale]
  have hk := hs.pos
  have hv : 2*K*legLimit (ξ/2) N ≤ legLimit ξ N := by linarith only [hb,mul_nonneg hk hh.le]
  have hc : ‖(1:ℂ)‖ ≤ (1:ℝ) := by simp
  have hz : 1*(K*‖L‖/t*(t*(Real.sqrt N)⁻¹))*(2*legLimit (ξ/2) N) ≤
      legLimit ξ N*(‖L‖*(Real.sqrt N)⁻¹) := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hv
      (show 0 ≤ ‖L‖*(Real.sqrt N)⁻¹ by positivity))
    rw [← mul_assoc (_/t),div_mul_cancel₀ _ ht.ne']
    ring
  simpa only [one_smul] using d.strip hq (Real.sqrt_pos.mpr ht) (Real.sqrt_le_one.mpr hu)
    hπ (Real.sq_sqrt ht.le) hm (by positivity) hf he hs ha hc hw hz p

theorem StripWindow.marked (h : StripWindow C α ξ ρ N) (ht : 0 < t)
    (hu : t ≤ 1) (hπ : 2*Real.pi*Real.sqrt t ≤ 1) (hm : 0 ≤ M) (hq : StronglyMeasurable Q)
    (ha : ‖a‖ ≤ 1/32) (L : Coordinates.Kinetic) (hσ : 0 ≤ σ)
    (d : TailKernel W hr Q (Real.sqrt t) (t^2*σ) N M (ξ/2) C α)
    (p : Seed.Cover (Real.sqrt t)) :
    TwinTests W p hr (fun v => stripJet flatLeg t a L * ((refSum t a 0:ℂ) • Q v))
      (legLimit ξ N*(‖L‖*σ)) (legLimit ξ N) ρ := by
  obtain ⟨γ,κ,K,hs,he,hf,hw,hb⟩ := h
  obtain ⟨hp,hp'⟩ := shape_zero ht hu (ha.trans (by norm_num : (1:ℝ)/32 ≤ 1/8))
  have hc : ‖(refSum t a 0:ℂ)‖ ≤ 2/t := by
    rw [Complex.norm_real,Real.norm_of_nonneg hp.le,le_div_iff₀ ht,mul_comm]
    exact hp'
  refine d.strip hq (Real.sqrt_pos.mpr ht) (Real.sqrt_le_one.mpr hu) hπ (Real.sq_sqrt ht.le)
    hm (by positivity) hf he hs ha hc hw ?_ p
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hb (show 0 ≤ ‖L‖*σ by positivity))
  field_simp
  ring

end Critical.LinearFlow.Meter
