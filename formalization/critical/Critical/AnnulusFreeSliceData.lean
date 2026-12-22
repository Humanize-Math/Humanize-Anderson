import Critical.AnnulusFreeSigned
import Critical.AnnulusFreePlate
import Critical.AnnulusFreeRecoveryScale
import Critical.AnnulusFreeRecord

/-! Physical fields supply the value, noise and primitive; only the projected kernel and its derivative must be localized independently. -/
noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory Metric FixedMass PAM4D
open scoped ENNReal FixedMass
local instance whirlPlateDataInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance whirlPlateDataVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 630000

variable {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n L : ℕ} [NeZero n] {N θ ℓ C R g d₀ m ε : ℝ} {x : UnitTorus}
local notation "S" => UnitTorus × UnitTorus
local notation "σ" => (volume : Measure UnitTorus)
local notation "K" => UnitTorusOperator
local notation "π₀" => Measure.prod (σ) (σ)
local notation "W" => C*Real.log N/n

structure SliceData (r : Regions UnitTorus μ) (x : UnitTorus) (C R g d₀ ε : ℝ)
    (cap H : ℝ) (hm : 4*L ≤ n) (v : View n N θ) (y : S) (Z : Cell n → Ω → ℝ)
    (b : Response μ n E) (F : Ω → K) (D : Ω → E →L[ℝ] K) (s : Set Ω)
    (P X : Ω → ℝ) (U : Ω → E →L[ℝ] ℝ) where
  α : Type
  [finite : Fintype α]
  a : α → Cell n
  core : b.Base r x N θ C g cap a
  ℓ : ℝ
  width : ℓ+1 ≤ C*Real.log N
  spread : 0 < (π₀).real (patch (1/(n:ℝ)) ℓ 0)
  field : S → Cell n → Ω → ℝ
  sensor : S → Cell n → Ω → E →L[ℝ] ℝ
  row : ∀ t, Row r x (C*Real.log N/n) (allowance N θ*R) (field t)
  action : ∀ t, Response.Sensing core (sensor t)
  constant : |∫ z, (b.derivative z - U z) b.constantMode ∂μ| ≤ g/N^6
  paired : |∫ z, (b.derivative z - U z) (b.vector z) ∂μ| ≤ (g*H/N^6)/4
  fieldError : |∫ z, (total b.Y z - X z)*P z ∂μ| ≤ (g*H/N^6)/4
  uncut : Cell n → Ω → ℝ
  price : Bill μ (linear Finset.univ (v.coeff x y) (fun i z => uncut i z - b.Y i z))
    (allowance N θ^14*((N^θ)⁻¹*R)/2)
  ordinary : Slices (μ.restrict s) v x ℓ ε F (fun t i z => ((π₀).real (patch (1/(n:ℝ)) ℓ 0))⁻¹ * ((1/2) * field t i z)) uncut
  applied : Slices (μ.restrict s) v x ℓ ε
    (fun z => D z (whirl hm b.Y Z b.basis b.primitive d₀ z))
    (fun t i z => (((π₀).real (patch (1/(n:ℝ)) ℓ 0))⁻¹ * (1/2)) * sensor t i z (whirl hm b.Y Z b.basis b.primitive d₀ z))
    (fun i z => b.D i z (whirl hm b.Y Z b.basis b.primitive d₀ z))
  reality : ∀ᵐ z ∂μ.restrict s,
    v.imagpart ℓ y (F z + D z (whirl hm b.Y Z b.basis b.primitive d₀ z)) = 0
  remote : Envelope (μ.restrict s) (fun z =>
    ‖v.distant ℓ y (F z + D z (whirl hm b.Y Z b.basis b.primitive d₀ z))‖) ε

variable {r : Regions UnitTorus μ} {hm : 4*L ≤ n} {v : View n N θ} {y : S}
    {Z : Cell n → Ω → ℝ} {b : Response μ n E}
    {cap H : ℝ} {F : Ω → K} {D : Ω → E →L[ℝ] K} {s : Set Ω}

variable {P X : Ω → ℝ} {U : Ω → E →L[ℝ] ℝ}

def SliceData.readings (p : SliceData r x C R g d₀ ε cap H hm v y Z b F D s P X U)
    (hi : b.Identities P U)
    (hc : Integrable (fun z => U z b.constantMode) μ ∧ d₀ = ∫ z, U z b.constantMode ∂μ)
    (hx : Integrable (fun z => X z * P z) μ ∧ m = 2*∫ z, X z * P z ∂μ)
    (h : b.Supplied r x N θ C R cap Z)
    (hn : 64 ≤ N) (ht : 0 < θ) (hu : θ ≤ 1/100000000)
    (hr : 0 ≤ R) (hR : R ≤ 2*H) (hd : g/4 ≤ |d₀|) (he : 153*H/N^5 ≤ ε) :
    Readings r x C R g d₀ m ε hm v y Z b F D s := by
  letI : Fintype p.α := p.finite
  have hc' := Response.slope_signed hc.1 p.constant hc.2
  have hx' := hi.paired_signed hx.1 p.paired p.fieldError hx.2
  have hl := Response.recovered_slope hn p.core.positive hd hc'
  let d : Response.Glide (p.core.prepare h hl) p.ℓ :=
    ⟨p.width,p.spread,p.field,p.sensor,p.row,fun t => p.core.side h hl (p.action t)⟩
  refine ⟨p.α,p.a,p.core.prepare h hl,p.ℓ,d,hd,?_,p.uncut,p.price,p.ordinary,?_,p.reality,p.remote⟩
  · exact ((p.core.prepare h hl).recovered_fee hn ht hu hr hR hd hc' hx').trans he
  exact p.applied

end Critical.Tangent.FreeSum
