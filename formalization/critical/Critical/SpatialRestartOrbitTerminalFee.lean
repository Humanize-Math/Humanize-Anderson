import Critical.SpatialRestartOrbitTerminalRegistered
noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory Metric FixedMass RealAxis Filter PAM4D
open scoped ENNReal FixedMass
local instance orbitLedgerFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance orbitLedgerVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 560000

variable {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n L : ℕ} [NeZero n] {N θ ℓ C R g d₀ m ε : ℝ} {x : UnitTorus}
local notation "S" => UnitTorus × UnitTorus
local notation "σ" => (volume : Measure UnitTorus)
local notation "π₀" => Measure.prod (σ) (σ)
local notation "U" => patch (1/(n:ℝ)) ℓ 0
local notation "K" => UnitTorusOperator
local notation "W" => C*Real.log N/n

variable {r : Regions UnitTorus μ} {hm : 4*L ≤ n} {v : View n N θ} {y : S}
    {Z : UnitTorus → Cell n → Ω → ℝ} {Y : UnitTorus → Cell n → Ω → ℝ}
    {h : UnitTorus → Cell n → E} {T : UnitTorus → Cell n → Ω → E}
    {F : Ω → K} {D : Ω → E →L[ℝ] K} {s : Set Ω} {c H : ℝ}

local notation "Q" => allowance N θ

theorem Checks.spin_fee (p : Checks r C R g d₀ m H c hm v y Y Z h T F D s)
    (hc : Clearance N θ C n L) (hr : 0 ≤ R) (hd₀ : g/4 ≤ |d₀|)
    (hg : 0 < g)
    (hs : ∀ (u : UnitTorus) k, L/(n:ℝ) ≤ dist u (u + displacement n (L:=L) k))
    (ht : ∀ t i, StronglyMeasurable[r.info (closedBall (tile t i) (W))] (T t i)) :
    ∀ᵐ t ∂σ, (∀ i, ‖h t i‖ ≤ 1) ∧
      ∀ I : Finset (Cell n), (I.card:ℝ) ≤ Q →
        Bill μ (localEnvelope hm (fun j z => c * Y t j z) (Z t)
          (fun j z => c • T t j z) I d₀) ((Q)^6*((N^θ)⁻¹*R/g)) := by
  filter_upwards [p] with t hp
  obtain ⟨b,hv,hp',he,⟨a⟩⟩ := hp
  letI := a.finite
  have hu' := a.core.unit
  have hprim := a.core.primitive
  have hs' := a.core.signal
  rw [he] at hu'
  rw [hp'] at hprim
  rw [hv] at hs'
  refine ⟨hu',fun I hI => ?_⟩
  refine Response.envelope_price hm hc hr ?_
    hd₀ hI a.core.pos a.core.room hg hs' a.core.noise hprim ?_
  · intro l k
    exact hc.separation.trans (hs (tile t l) k)
  intro l _
  exact ((ht t l).const_smul c).norm.measurable

end Critical.Tangent.FreeSum
