import Critical.TransitArcLegColumns
import Critical.TransitArcLegDecay
import Critical.TransitArcLegFlatBudget
import Critical.TransitArcMeanWaves

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 350000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcMeanKernelSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2

open Shield.Alarm Shield.Alarm.Mass Shield.Alarm.OffBall Seed ProbabilityTheory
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



open TwoLoop.Return.Difference Trajectory.Body
variable {ξ : ℝ}

theorem mean_kernel (ht : 0 < t) (hu : t ≤ 1) (hr : 0 < t/512) (hk : 0 < κ)
    (hσ : 0 ≤ σ) (hc : 0 ≤ K) (hK : K ≤ legLimit ξ N)
    (hw : FlatWindow κ ξ N)
    (h₁ : KernelRowData W p hr Q (K*(t*σ)) D κ) :
    ∀ i j, ∃ f : (ℕ → Ω) → ℝ, Integrable f μ₀ ∧ (∫ z, f z ∂μ₀) ≤ N^ξ*σ ∧
      ∀ᵐ z ∂μ₀, MeanLow t i j (Q z) (f z) := by
  obtain ⟨X,hx,hx'⟩ := h₁.pairs (K:=K) (B:=σ) ht (by positivity) (by positivity)
    hc (le_of_eq (by ring))
  obtain ⟨V,hv,hv',hl,_⟩ := joint_rows ht hu hk hσ hσ hc hx hx hx' hx'
  obtain ⟨C,hC,_,hpaid⟩ := hw.2
  have hp := packing_nonneg κ
  have hx₀ : ∀ᵐ z ∂μ₀, CellDecay p (stripHeat flatLeg t*Q z*stripHeat flatLeg t) κ σ
      (fun l => V l z) := by
    simp_rw [flat_padded ht hr]
    exact hl
  intro i j
  obtain ⟨f,hi,he,hm⟩ := mean_waves (i:=i) (j:=j) ht hu hk hσ
    (by positivity : 0 < 1+packing κ*(K+K)) hv hv' hx₀
  refine ⟨f,hi,he.trans (le_trans ?_ (hpaid hc hσ hK)),hm⟩
  have hs : 0 ≤ shellFactor κ := by
    have hh₁ := packing_nonneg (κ/2)
    have hh₂ := packing_nonneg (κ/2/2)
    unfold shellFactor
    positivity
  unfold rowEnergy
  apply le_mul_of_one_le_left (by positivity)
  linarith only [hC]

end Critical.LinearFlow.Meter
