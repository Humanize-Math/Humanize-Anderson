import Critical.TransitArcLegColumns

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 240000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcLegCenteredSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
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



structure CenteredKernel (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (p : Seed.Cover (Real.sqrt t)) (hr : 0 < t/512) (d : Modes.Sample (ℕ → Ω))
    (a L : Coordinates.Kinetic) (η K D κ : ℝ) : Prop where
  center : ∃ T : (ℕ → Ω) → Op, (∀ z, T z e₀ = rawColumn d t a z e₀) ∧
    KernelRowData W p hr T (K*(t*η⁻¹)) D κ ∧
    KernelRowData W p hr (fun z => stripJet flatLeg t a L*T z) (K*(‖L‖*η⁻¹)) D κ

theorem CenteredKernel.fields {hr : 0 < t/512} (h : CenteredKernel W p hr d a L η K D κ)
    (ht : 0 < t) (hu : t ≤ 1) (ha : ‖a‖ ≤ 1/8) (hk : 0 < κ) (hd : 0 < D)
    (hc : 0 ≤ K) (hn : 0 < η) :
    NoiseLeg W p (smoothColumn flatLeg d t a) (t*rowFactor κ K*η⁻¹) D (κ/8) ∧
    NoiseLeg W p (smoothEnergy flatLeg d t a L) (rowFactor κ K*‖L‖*η⁻¹) D (κ/8) := by
  obtain ⟨T,he,h₁,h₂⟩ := h.center
  have hw := Real.sqrt_pos.mpr ht
  have hx (z : ℕ → Ω) : smoothColumn flatLeg d t a z = padded hr (T z) e₀ := by
    rw [← flat_padded ht hr,ContinuousLinearMap.mul_apply,strip_zero flatLeg ht,
      ContinuousLinearMap.mul_apply,he,columnOp_apply ht,columnOp,ContinuousLinearMap.mul_apply,
      strip_zero flatLeg ht,ContinuousLinearMap.mul_apply]
    rfl
  refine ⟨(h₁.rows hw (by positivity)).price (K:=K) (C:=t*η⁻¹) ht hu hk (by positivity)
    hd hx (by positivity) rfl (by ring),
    (h₂.rows hw (by positivity)).price (K:=K) (C:=‖L‖*η⁻¹) ht hu hk (by positivity)
      hd ?_ (by positivity) rfl (by ring)⟩
  intro z
  rw [smoothEnergy,hx,← padded_product ht ha hr,ContinuousLinearMap.mul_apply,flat_padded ht hr]

theorem CenteredKernel.terminal {hr : 0 < t/512}
    (h : CenteredKernel W p hr d a L (Real.sqrt N) K D κ)
    (ht : 0 < t) (hu : t ≤ 1) (ha : ‖a‖ ≤ 1/8) (hk : 0 < κ) (hc : 0 ≤ K) (hn : 0 < N)
    (hh : LegPrices (rowFactor κ K) D (κ/8) Z) :
    EndLegs ν₀ d t a L N Z := by
  obtain ⟨h₁,h₂⟩ := h.fields ht hu ha hk hh.width hc (Real.sqrt_pos.mpr hn)
  exact noise_end ht hh h₁ h₂

end Critical.LinearFlow.Meter
