import Critical.TransitArcLegPoint
import Critical.TransitArcLegEnergy
import Critical.TransitArcLegPair

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 240000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcLegDecaySeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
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

variable {i j : Fin b.n} {r : ℝ} {hr : 0 < r}


theorem row_cancel (ht : 0 < t) (ha : 0 ≤ A)
    (h : A ≤ t*B) :
    (4*Real.sqrt t)^4*(A/blockScale (Real.sqrt t)) ≤ B := by
  have hw := Real.sqrt_pos.mpr ht
  rw [blockScale,Real.sq_sqrt ht.le]
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  have he : A ≤ 16*t*B := by linarith only [h,ha]
  exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (4*Real.sqrt t)^4)).trans_eq (by ring)

theorem KernelRowData.pairs (h : KernelRowData W p hr Q A D κ)
    (ht : 0 < t) (ha : 0 ≤ A) (hb : 0 ≤ B) (hk : 0 ≤ K) (hs : A ≤ t*(B*K)) :
    ∃ Y : Fin p.n → Fin p.n → (ℕ → Ω) → ℝ, (∀ i j, Energy ν₀ (Y i j) K) ∧
      ∀ᵐ z ∂μ₀, PairDecay p (padded hr (Q z)) (2*κ) B (fun i j => Y i j z) := by
  have hw := Real.sqrt_pos.mpr ht
  let c := fun i j => Real.exp (-(2*κ)*(dist (p.center i) (p.center j)/Real.sqrt t))
  have h₀ (i j) : ∃ f : (ℕ → Ω) → ℝ, Energy ν₀ f K ∧
      ∀ᵐ z ∂μ₀, Real.sqrt (kernelPower (p.center j) (p.center i) (Real.sqrt t) hr (Q z)) ≤
        B*c i j*f z := by
    have hc : 0 ≤ c i j := (Real.exp_pos _).le
    have hn : 0 ≤ rowPrice p j i κ A := mul_nonneg ha (Real.exp_pos _).le
    refine (h.price j i).split hw (div_nonneg hn (by unfold blockScale; positivity)) hk
      (mul_nonneg hb hc) (row_cancel ht hn ?_)
    rw [rowPrice,dist_comm (p.center j)]
    exact (mul_le_mul_of_nonneg_right hs hc).trans_eq (by ring)
  choose Y hY he using h₀
  refine ⟨Y,hY,?_⟩
  have hall := ae_all_iff.mpr (fun i => ae_all_iff.mpr (he i))
  filter_upwards [hall] with z hz
  intro i j u v hu hv
  refine (kernel_pair hr (Q z) hu hv).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ((hz i j).trans_eq ?_) (norm_nonneg _)) (norm_nonneg _))
  exact mul_right_comm _ _ _

end Critical.LinearFlow.Meter
