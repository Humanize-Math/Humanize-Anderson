import PaperAlignment.CommonSegmentFlat

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 350000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance commonSegmentKernelSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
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
variable {a₀ : HeatSymbol} {a m L : Coordinates.Kinetic} {s η σ N Z : ℝ}
  {p : Seed.Cover (Real.sqrt t)} {d : Modes.Sample (ℕ → Ω)} {Q : (ℕ → Ω) → Op}



open TwoLoop.Return.Difference Trajectory.Body
variable {ξ : ℝ}

theorem segment_noise_legs (ht : 0 < t) (hd : 0 < D)
    (hx : NoiseLeg W p (smoothColumn a₀ d t (segmentAt a m s)) (t*K*η⁻¹) D κ)
    (hy : NoiseLeg W p (smoothEnergy a₀ d t (segmentAt a m s) (-(a-m))) (K*‖a-m‖*η⁻¹) D κ)
    (hq : NoiseLeg W p (fun z => stripHeat a₀ t (Q z e₀)) (t^2*K*σ) D κ)
    (hc : NoiseLeg W p (smoothCross a₀ t (segmentAt a m s) (-(a-m)) Q) (K*‖a-m‖*σ) D κ) :
    SegmentThermalLegs ν₀ a₀ p d a m s Q η σ K D κ := by
  have hw := Real.sqrt_pos.mpr ht
  have hu := NoiseLeg.unit W p ht D κ
  exact ⟨hu.legs hx hw hd,hx.legs hy hw hd,hu.legs hq hw hd,hx.legs hc hw hd⟩

theorem segment_kernel_pin (ht : 0 < t) (hu : t ≤ 1) (ha : ‖a‖ ≤ 1/8) (hm : ‖m‖ ≤ 1/8) (hs : s ∈ Icc (0:ℝ) 1)
    (hr : 0 < t/512) (hk : 0 < κ) (hσ : 0 ≤ σ) (hc : 0 ≤ K) (hK : K ≤ legLimit ξ N)
    (hw : FlatWindow κ ξ N)
    (h₁ : KernelRowData W p hr Q (K*(t^2*σ)) D κ)
    (h₂ : KernelRowData W p hr (fun z =>
      stripJet flatLeg t (segmentAt a m s) (-(a-m))*((refSum t (segmentAt a m s) 0:ℂ) • Q z))
      (K*(‖-(a-m)‖*σ)) D κ) :
    ∀ i j, ∃ f : (ℕ → Ω) → ℝ, Integrable f μ₀ ∧ (∫ z, f z ∂μ₀) ≤ N^ξ*σ ∧
      ∀ᵐ z ∂μ₀, SegmentPinMeasured t a m s i j (Q z) (f z) := by
  obtain ⟨X,hx,hx'⟩ := h₁.pairs (K:=K) (B:=t*σ) ht (by positivity) (by positivity)
    hc (le_of_eq (by ring))
  obtain ⟨Y,hy,hy'⟩ := h₂.pairs (K:=K) (B:=‖a-m‖*σ/t) ht (by positivity) (by positivity)
    hc (le_of_eq (by rw [norm_neg]; field_simp; ring))
  obtain ⟨V,hv,hv',hl,hg⟩ := joint_rows ht hu hk (by positivity) (by positivity) hc hx hy hx' hy'
  obtain ⟨C,hC,hf,hpaid⟩ := hw.2
  have hp := packing_nonneg κ
  have hx₀ : ∀ᵐ z ∂μ₀, CellDecay p (stripHeat flatLeg t*Q z*stripHeat flatLeg t) κ (t*σ)
      (fun l => V l z) := by
    simp_rw [flat_padded ht hr]
    exact hl
  have hy₀ : ∀ᵐ z ∂μ₀, CellDecay p (segmentFlatMixed t a m s (Q z)) κ (‖a-m‖*σ/t)
      (fun l => V l z) := by
    filter_upwards [hg] with z hz
    rw [segmentFlatMixed,mul_assoc (stripJet flatLeg t (segmentAt a m s) (-(a-m))),
      mul_assoc (stripJet flatLeg t (segmentAt a m s) (-(a-m))),padded_product ht (segment_norm ha hm hs) hr]
    exact hz
  intro i j
  obtain ⟨f,hi,he,hpin⟩ := segment_flat_waves (i:=i) (j:=j) ht hu ha hm hs hk hC hσ
    (by positivity : 0 < 1+packing κ*(K+K)) (hf ht hu _ (direction_bound i j))
    hv hv' hx₀ hy₀
  exact ⟨f,hi,he.trans (hpaid hc hσ hK),hpin⟩

end Critical.LinearFlow.Meter
