import Critical.TransitArcLegColumns
import Critical.TransitArcLegDecay
import Critical.TransitArcLegFlatBudget
import Critical.TransitArcLegWaves

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 350000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcLegKernelPinSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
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

theorem kernel_pin (ht : 0 < t) (hu : t ≤ 1) (ha : ‖a‖ ≤ 1/8) (hs : s ∈ Icc (0:ℝ) 1)
    (hr : 0 < t/512) (hk : 0 < κ) (hσ : 0 ≤ σ) (hc : 0 ≤ K) (hK : K ≤ legLimit ξ N)
    (hw : FlatWindow κ ξ N)
    (h₁ : KernelRowData W p hr Q (K*(t^2*σ)) D κ)
    (h₂ : KernelRowData W p hr (fun z =>
      stripJet flatLeg t (line a s) (-a)*((refSum t (line a s) 0:ℂ) • Q z))
      (K*(‖-a‖*σ)) D κ) :
    ∀ i j, ∃ f : (ℕ → Ω) → ℝ, Integrable f μ₀ ∧ (∫ z, f z ∂μ₀) ≤ N^ξ*σ ∧
      ∀ᵐ z ∂μ₀, PinMeasured t a s i j (Q z) (f z) := by
  obtain ⟨X,hx,hx'⟩ := h₁.pairs (K:=K) (B:=t*σ) ht (by positivity) (by positivity)
    hc (le_of_eq (by ring))
  obtain ⟨Y,hy,hy'⟩ := h₂.pairs (K:=K) (B:=‖a‖*σ/t) ht (by positivity) (by positivity)
    hc (le_of_eq (by rw [norm_neg]; field_simp; ring))
  obtain ⟨V,hv,hv',hl,hg⟩ := joint_rows ht hu hk (by positivity) (by positivity) hc hx hy hx' hy'
  obtain ⟨C,hC,hf,hpaid⟩ := hw.2
  have hp := packing_nonneg κ
  have hx₀ : ∀ᵐ z ∂μ₀, CellDecay p (stripHeat flatLeg t*Q z*stripHeat flatLeg t) κ (t*σ)
      (fun l => V l z) := by
    simp_rw [flat_padded ht hr]
    exact hl
  have hy₀ : ∀ᵐ z ∂μ₀, CellDecay p (flatMixed t a s (Q z)) κ (‖a‖*σ/t)
      (fun l => V l z) := by
    filter_upwards [hg] with z hz
    rw [flatMixed,mul_assoc (stripJet flatLeg t (line a s) (-a)),
      mul_assoc (stripJet flatLeg t (line a s) (-a)),padded_product ht (line_norm ha hs) hr]
    exact hz
  intro i j
  obtain ⟨f,hi,he,hm⟩ := flat_waves (i:=i) (j:=j) ht hu ha hs hk hC hσ
    (by positivity : 0 < 1+packing κ*(K+K)) (hf ht hu _ (direction_bound i j))
    hv hv' hx₀ hy₀
  exact ⟨f,hi,he.trans (hpaid hc hσ hK),hm⟩

end Critical.LinearFlow.Meter
