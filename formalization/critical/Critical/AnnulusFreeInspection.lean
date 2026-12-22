import Critical.AnnulusFreeDensity
import Critical.AnnulusFreeClippedBias

/-! A local estimate on every row controls the original two-ended heat
measurement, with the full annular motion. Each expectation here is
with respect to the actual tape law or its restriction to the good set. -/
noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory Metric FixedMass RealAxis Filter PAM4D
open scoped ENNReal FixedMass
local instance whirlRowsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance whirlRowsVolume :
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

structure Inspection (r : Regions UnitTorus μ) (x : UnitTorus) (C R g d₀ m ε : ℝ)
    (hm : 4*L ≤ n) (v : View n N θ) (y : S) (Z : Cell n → Ω → ℝ)
    (b : Response μ n E) (F : Ω → K) (D : Ω → E →L[ℝ] K) (s : Set Ω) where
  α : Type
  [finite : Fintype α]
  a : α → Cell n
  core : b.Ready r x N θ C R g a Z
  ℓ : ℝ
  bias : Bias r x N θ C R ℓ n
  calibration : b.fee N θ R g d₀ m ≤ ε
  measured : Measurable (reads hm b.Y Z b.basis b.primitive b.D (v.coeff x y) d₀)
  noise : Measurable (Function.uncurry (bias.point v y))
  patchIntegral : ∀ z, IntegrableOn (fun a => bias.point v y a z)
    (patch (1/(n:ℝ)) ℓ 0) (π₀)
  uncut : Cell n → Ω → ℝ
  price : Bill μ (linear Finset.univ (v.coeff x y) (fun i z => uncut i z - b.Y i z))
    (allowance N θ^14*((N^θ)⁻¹*R)/2)
  field : ∀ i, Bill (μ.restrict s) (fun z => v.cellMean ℓ x (F z) i - uncut i z) ε
  test : ∀ i, Bill (μ.restrict s) (fun z =>
    v.cellMean ℓ x (D z (whirl hm b.Y Z b.basis b.primitive d₀ z)) i -
      b.D i z (whirl hm b.Y Z b.basis b.primitive d₀ z)) ε
  actual : Measurable (fun p : (S) × Ω => ∑ i, v.displacementError x y
    (F p.2 + D p.2 (whirl hm b.Y Z b.basis b.primitive d₀ p.2)) i p.1)
  shifted : ∀ t ∈ patch (1/(n:ℝ)) ℓ 0, ∀ i, Bill (μ.restrict s) (fun z =>
    (π₀).real (patch (1/(n:ℝ)) ℓ 0) * (v.localValue x
      (F z + D z (whirl hm b.Y Z b.basis b.primitive d₀ z)) i t - bias.kernel t i z)) ε
  reality : ∀ᵐ z ∂μ.restrict s,
    v.imagpart ℓ y (F z + D z (whirl hm b.Y Z b.basis b.primitive d₀ z)) = 0
  remote : Envelope (μ.restrict s) (fun z =>
    ‖v.distant ℓ y (F z + D z (whirl hm b.Y Z b.basis b.primitive d₀ z))‖) ε

variable {r : Regions UnitTorus μ} {hm : 4*L ≤ n} {v : View n N θ} {y : S}
    {Z : Cell n → Ω → ℝ} {b : Response μ n E}
    {F : Ω → K} {D : Ω → E →L[ℝ] K} {s : Set Ω}

theorem Inspection.bill (p : Inspection r x C R g d₀ m ε hm v y Z b F D s)
    (hp : Price N θ C) (hw : (2:ℝ)*L ≤ N^(θ/2)) (h : Displaces N θ C)
    (hl : Clearance N θ C n L) (hr : 0 ≤ R) (hd : d₀ ≠ 0)
    (hs : ∀ (k : Step L) (u : UnitTorus), L/(n:ℝ) ≤ dist u (u + displacement n k)) :
    eLpNorm (fun z => v.touch y (F z + D z (whirl hm b.Y Z b.basis b.primitive d₀ z)))
      128 (μ.restrict s) ≤ ENNReal.ofReal
      ((N^θ)^(1/8:ℝ)*((N^θ)⁻¹*R + |m|/g) + (2+4*v.envelope)*ε) := by
  letI := p.finite
  let G (z : Ω) := D z (whirl hm b.Y Z b.basis b.primitive d₀ z)
  have he := p.remote.nn
  have ha := p.price.add (p.bias.half_price v y h hl.large hr p.noise)
  rw [add_halves] at ha
  have hu := p.core.offset hm v y hp hw hl hr
    (fun _ k => hl.separation.trans (hs k _)) ha hd p.calibration p.measured
  have hb := Response.both_uncut p.uncut (b:=b) (Z:=Z) (μ:=μ.restrict s)
    (d₀:=d₀) (ℓ:=p.ℓ) (x:=x) (v:=v) (F:=F) (G:=G) hm he he y p.field p.test
  have hc := p.bias.difference v y (fun z => F z + G z) he p.noise p.actual
    p.patchIntegral p.shifted
  refine le_trans (hu.compare (((bill_absolute hb).add (bill_absolute hc)).add p.remote.choose_spec.1)
    ?_) (ENNReal.ofReal_le_ofReal (le_of_eq (by ring)))
  filter_upwards [p.reality,p.remote.choose_spec.2] with z hz hremote
  rw [v.decomposition p.ℓ x y,hz,add_zero]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real,Real.norm_eq_abs,← add_assoc]
  rw [←add_assoc (reads hm b.Y Z b.basis b.primitive b.D (v.coeff x y) d₀ z)]
  exact add_le_add (add_triangle _ _ _ _) hremote
where
  add_triangle (a b c d : ℝ) : |a+b| ≤ |c+d| + (|a-c| + |b-d|) := by
    conv_lhs => rw [show a+b = c+d+((a-c)+(b-d)) by ring]
    exact (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))

end Critical.Tangent.FreeSum
