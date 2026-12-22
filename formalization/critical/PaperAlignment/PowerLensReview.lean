import PaperAlignment.PowerLensRows
import Critical.AnnulusFreeInspection
import Critical.AnnulusFreeRecord
import Critical.AnnulusFreeSliceData

noncomputable section

namespace Critical.Tangent.FreeSum
open MeasureTheory Metric FixedMass RealAxis Filter PAM4D
open scoped ENNReal FixedMass
local instance lensReviewwhirlRowsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance lensReviewwhirlRowsVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 890000
set_option Elab.async false

variable {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n L : ℕ} [NeZero n] {N θ ℓ C R g d₀ m ε : ℝ} {x : UnitTorus}
local notation "S" => UnitTorus × UnitTorus
local notation "σ" => (volume : Measure UnitTorus)
local notation "π₀" => Measure.prod (σ) (σ)
local notation "U" => patch (1/(n:ℝ)) ℓ 0
local notation "K" => UnitTorusOperator
local notation "W" => C*Real.log N/n
structure LensInspection (r : Regions UnitTorus μ) (x : UnitTorus) (C R g d₀ m ε : ℝ)
    (hm : 4*L ≤ n) {v : View n N θ} (ℒ : Lens v) (y : S) (Z : Cell n → Ω → ℝ)
    (b : Response μ n E) (F : Ω → K) (D : Ω → E →L[ℝ] K) (s : Set Ω) where
  α : Type
  [finite : Fintype α]
  a : α → Cell n
  core : b.Ready r x N θ C R g a Z
  ℓ : ℝ
  bias : Bias r x N θ C R ℓ n
  calibration : b.fee N θ R g d₀ m ≤ ε
  measured : Measurable (reads hm b.Y Z b.basis b.primitive b.D (ℒ.coeff x y) d₀)
  noise : Measurable (Function.uncurry (bias.lensPoint ℒ y))
  patchIntegral : ∀ z, IntegrableOn (fun a => bias.lensPoint ℒ y a z)
    (patch (1/(n:ℝ)) ℓ 0) (π₀)
  uncut : Cell n → Ω → ℝ
  price : Bill μ (linear Finset.univ (ℒ.coeff x y) (fun i z => uncut i z - b.Y i z))
    (allowance N θ^14*((N^θ)⁻¹*R)/2)
  field : ∀ i, Bill (μ.restrict s) (fun z => v.cellMean ℓ x (F z) i - uncut i z) ε
  test : ∀ i, Bill (μ.restrict s) (fun z =>
    v.cellMean ℓ x (D z (whirl hm b.Y Z b.basis b.primitive d₀ z)) i -
      b.D i z (whirl hm b.Y Z b.basis b.primitive d₀ z)) ε
  actual : Measurable (fun p : (S) × Ω => ∑ i, ℒ.displacementError x y
    (F p.2 + D p.2 (whirl hm b.Y Z b.basis b.primitive d₀ p.2)) i p.1)
  shifted : ∀ t ∈ patch (1/(n:ℝ)) ℓ 0, ∀ i, Bill (μ.restrict s) (fun z =>
    (π₀).real (patch (1/(n:ℝ)) ℓ 0) * (v.localValue x
      (F z + D z (whirl hm b.Y Z b.basis b.primitive d₀ z)) i t - bias.kernel t i z)) ε
  reality : ∀ᵐ z ∂μ.restrict s,
    ℒ.imagpart ℓ y (F z + D z (whirl hm b.Y Z b.basis b.primitive d₀ z)) = 0
  remote : Envelope (μ.restrict s) (fun z =>
    ‖ℒ.distant ℓ y (F z + D z (whirl hm b.Y Z b.basis b.primitive d₀ z))‖) ε

variable {r : Regions UnitTorus μ} {hm : 4*L ≤ n} {v : View n N θ} {ℒ : Lens v} {y : S}
    {Z : Cell n → Ω → ℝ} {b : Response μ n E}
    {F : Ω → K} {D : Ω → E →L[ℝ] K} {s : Set Ω}

theorem LensInspection.bill (p : LensInspection r x C R g d₀ m ε hm ℒ y Z b F D s)
    (hp : Price N θ C) (hw : (2:ℝ)*L ≤ N^(θ/2)) (h : Displaces N θ C)
    (hl : Clearance N θ C n L) (hr : 0 ≤ R) (hd : d₀ ≠ 0)
    (hs : ∀ (k : Step L) (u : UnitTorus), L/(n:ℝ) ≤ dist u (u + displacement n k)) :
    eLpNorm (fun z => ℒ.touch y (F z + D z (whirl hm b.Y Z b.basis b.primitive d₀ z)))
      128 (μ.restrict s) ≤ ENNReal.ofReal
      ((N^θ)^(1/8:ℝ)*((N^θ)⁻¹*R + |m|/g) + (2+4*v.envelope)*ε) := by
  letI := p.finite
  let G (z : Ω) := D z (whirl hm b.Y Z b.basis b.primitive d₀ z)
  have he := p.remote.nn
  have ha := p.price.add (p.bias.lensHalf ℒ y h hl.large hr p.noise)
  rw [add_halves] at ha
  have hu := p.core.lensOffset hm ℒ y hp hw hl hr
    (fun _ k => hl.separation.trans (hs k _)) ha hd p.calibration p.measured
  have hb := Response.lensBoth p.uncut (b:=b) (Z:=Z) (μ:=μ.restrict s)
    (d₀:=d₀) (ℓ:=p.ℓ) (x:=x) (v:=v) (ℒ:=ℒ) (F:=F) (G:=G) hm he he y p.field p.test
  have hc := p.bias.lensDifference ℒ y (fun z => F z + G z) he p.noise p.actual
    p.patchIntegral p.shifted
  refine le_trans (hu.compare (((bill_absolute hb).add (bill_absolute hc)).add p.remote.choose_spec.1)
    ?_) (ENNReal.ofReal_le_ofReal (le_of_eq (by ring)))
  filter_upwards [p.reality,p.remote.choose_spec.2] with z hz hremote
  rw [ℒ.decomposition p.ℓ x y,hz,add_zero]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real,Real.norm_eq_abs,← add_assoc]
  rw [←add_assoc (reads hm b.Y Z b.basis b.primitive b.D (ℒ.coeff x y) d₀ z)]
  exact add_le_add (add_triangle _ _ _ _) hremote
where
  add_triangle (a b c d : ℝ) : |a+b| ≤ |c+d| + (|a-c| + |b-d|) := by
    conv_lhs => rw [show a+b = c+d+((a-c)+(b-d)) by ring]
    exact (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))


end Critical.Tangent.FreeSum

namespace Critical.Tangent.FreeSum
open MeasureTheory Metric FixedMass PAM4D
open scoped ENNReal FixedMass
local instance lensReviewwhirlRecordInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance lensReviewwhirlRecordVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 890000
set_option Elab.async false

variable {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n L : ℕ} [NeZero n] {N θ ℓ C R g d₀ m ε : ℝ} {x : UnitTorus}
local notation "S" => UnitTorus × UnitTorus
local notation "σ" => (volume : Measure UnitTorus)
local notation "K" => UnitTorusOperator
local notation "W" => C*Real.log N/n
structure LensReadings (r : Regions UnitTorus μ) (x : UnitTorus) (C R g d₀ m ε : ℝ)
    (hm : 4*L ≤ n) {v : View n N θ} (ℒ : Lens v) (y : S) (Z : Cell n → Ω → ℝ)
    (b : Response μ n E) (F : Ω → K) (D : Ω → E →L[ℝ] K) (s : Set Ω) where
  α : Type
  [finite : Fintype α]
  a : α → Cell n
  core : b.Ready r x N θ C R g a Z
  ℓ : ℝ
  glide : Response.Glide core ℓ
  positive : g/4 ≤ |d₀|
  calibration : b.fee N θ R g d₀ m ≤ ε
  uncut : Cell n → Ω → ℝ
  price : Bill μ (linear Finset.univ (ℒ.coeff x y) (fun i z => uncut i z - b.Y i z))
    (allowance N θ^14*((N^θ)⁻¹*R)/2)
  ordinary : Slices (μ.restrict s) v x ℓ ε F glide.primary uncut
  applied : Slices (μ.restrict s) v x ℓ ε
    (fun z => D z (whirl hm b.Y Z b.basis b.primitive d₀ z))
    (fun t i z => glide.derivative t i z (whirl hm b.Y Z b.basis b.primitive d₀ z))
    (fun i z => b.D i z (whirl hm b.Y Z b.basis b.primitive d₀ z))
  reality : ∀ᵐ z ∂μ.restrict s,
    ℒ.imagpart ℓ y (F z + D z (whirl hm b.Y Z b.basis b.primitive d₀ z)) = 0
  remote : Envelope (μ.restrict s) (fun z =>
    ‖ℒ.distant ℓ y (F z + D z (whirl hm b.Y Z b.basis b.primitive d₀ z))‖) ε

variable {r : Regions UnitTorus μ} {hm : 4*L ≤ n} {v : View n N θ} {ℒ : Lens v} {y : S}
    {Z : Cell n → Ω → ℝ} {b : Response μ n E}
    {F : Ω → K} {D : Ω → E →L[ℝ] K} {s : Set Ω}

def LensReadings.install (p : LensReadings r x C R g d₀ m ε hm ℒ y Z b F D s)
    (hl : Clearance N θ C n L) (hr : 0 ≤ R)
    (hs : ∀ (k : Step L) (u : UnitTorus), L/(n:ℝ) ≤ dist u (u + displacement n k))
    (hu : ∀ (k : Step L) (u : UnitTorus), dist u (u + displacement n k) ≤ 2*(L:ℝ)/n) :
    LensInspection r x C R g d₀ m ε hm ℒ y Z b F D s := by
  letI : Fintype p.α := p.finite
  have he (i : Cell n) (k : Step L) := hl.separation.trans (hs k (tile x i))
  have hh (i : Cell n) (k : Step L) := hu k (tile x i)
  let a := p.glide.bias hm hl hr he hh p.positive
  have h₀ (t : S) (i : Cell n) (z : Ω) : a.kernel t i z =
      p.glide.primary t i z + p.glide.derivative t i z
        (whirl hm b.Y Z b.basis b.primitive d₀ z) :=
    p.glide.kernel hm hl hr he hh p.positive t i z
  refine ⟨p.α,p.a,p.core,p.ℓ,a,p.calibration,?_,?_,?_,
    p.uncut,p.price,p.ordinary.cost p.remote.nn,p.applied.cost p.remote.nn,
    p.ordinary.lensDisplaced p.applied ℒ y,?_,p.reality,p.remote⟩
  · exact Finset.measurable_sum _ fun i _ =>
      measurable_const.mul ((p.core.signal.centered.measured i).add (p.applied.measured_mean i))
  · change Measurable (fun q : (S) × Ω => ∑ i,
      (ℒ.shifted x y q.1 i - ℒ.coeff x y i) * a.kernel q.1 i q.2)
    simp_rw [h₀]
    exact p.ordinary.lensChanged p.applied ℒ y
  · intro z
    simp only [Bias.lensPoint,h₀]
    exact p.ordinary.lensIntegrable p.applied ℒ y z
  · intro t ht i
    simp_rw [h₀]
    exact p.ordinary.pair p.applied ht i


end Critical.Tangent.FreeSum

namespace Critical.Tangent.FreeSum
open MeasureTheory Metric FixedMass PAM4D
open scoped ENNReal FixedMass
local instance lensReviewwhirlPlateDataInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance lensReviewwhirlPlateDataVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 890000
set_option Elab.async false

variable {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n L : ℕ} [NeZero n] {N θ ℓ C R g d₀ m ε : ℝ} {x : UnitTorus}
local notation "S" => UnitTorus × UnitTorus
local notation "σ" => (volume : Measure UnitTorus)
local notation "K" => UnitTorusOperator
local notation "π₀" => Measure.prod (σ) (σ)
local notation "W" => C*Real.log N/n
structure LensSliceData (r : Regions UnitTorus μ) (x : UnitTorus) (C R g d₀ ε : ℝ)
    (cap H : ℝ) (hm : 4*L ≤ n) {v : View n N θ} (ℒ : Lens v) (y : S) (Z : Cell n → Ω → ℝ)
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
  price : Bill μ (linear Finset.univ (ℒ.coeff x y) (fun i z => uncut i z - b.Y i z))
    (allowance N θ^14*((N^θ)⁻¹*R)/2)
  ordinary : Slices (μ.restrict s) v x ℓ ε F (fun t i z => ((π₀).real (patch (1/(n:ℝ)) ℓ 0))⁻¹ * ((1/2) * field t i z)) uncut
  applied : Slices (μ.restrict s) v x ℓ ε
    (fun z => D z (whirl hm b.Y Z b.basis b.primitive d₀ z))
    (fun t i z => (((π₀).real (patch (1/(n:ℝ)) ℓ 0))⁻¹ * (1/2)) * sensor t i z (whirl hm b.Y Z b.basis b.primitive d₀ z))
    (fun i z => b.D i z (whirl hm b.Y Z b.basis b.primitive d₀ z))
  reality : ∀ᵐ z ∂μ.restrict s,
    ℒ.imagpart ℓ y (F z + D z (whirl hm b.Y Z b.basis b.primitive d₀ z)) = 0
  remote : Envelope (μ.restrict s) (fun z =>
    ‖ℒ.distant ℓ y (F z + D z (whirl hm b.Y Z b.basis b.primitive d₀ z))‖) ε

variable {r : Regions UnitTorus μ} {hm : 4*L ≤ n} {v : View n N θ} {ℒ : Lens v} {y : S}
    {Z : Cell n → Ω → ℝ} {b : Response μ n E}
    {cap H : ℝ} {F : Ω → K} {D : Ω → E →L[ℝ] K} {s : Set Ω}

variable {P X : Ω → ℝ} {U : Ω → E →L[ℝ] ℝ}

def LensSliceData.readings (p : LensSliceData r x C R g d₀ ε cap H hm ℒ y Z b F D s P X U)
    (hi : b.Identities P U)
    (hc : Integrable (fun z => U z b.constantMode) μ ∧ d₀ = ∫ z, U z b.constantMode ∂μ)
    (hx : Integrable (fun z => X z * P z) μ ∧ m = 2*∫ z, X z * P z ∂μ)
    (h : b.Supplied r x N θ C R cap Z)
    (hn : 64 ≤ N) (ht : 0 < θ) (hu : θ ≤ 1/100000000)
    (hr : 0 ≤ R) (hR : R ≤ 2*H) (hd : g/4 ≤ |d₀|) (he : 153*H/N^5 ≤ ε) :
    LensReadings r x C R g d₀ m ε hm ℒ y Z b F D s := by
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

end
