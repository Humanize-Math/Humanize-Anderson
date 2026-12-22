import Critical.AnnulusFreeBalancedSensor
import Critical.AnnulusFreeCellsPrice
import Critical.AnnulusFreePairedPrice
import Critical.AnnulusFreeReduction
import Critical.AnnulusFreeTailCost
import Critical.AnnulusFreeExterior
import Critical.AnnulusFreeReality
import Critical.AnnulusFreeFrame
import Critical.AnnulusFreeSliceData

noncomputable section
namespace Critical.Tangent.FreeSum
open Cylindrical.Channel
open MeasureTheory Metric FixedMass PAM4D
open scoped ENNReal FixedMass
local instance whirlFocusedFieldInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance whirlFocusedFieldVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 630000

variable {Ω : Type*} {l : ℕ}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n L : ℕ} [NeZero n] {N θ ℓ C R g d₀ m ε : ℝ} {x : UnitTorus}
local notation "S" => UnitTorus × UnitTorus
local notation "σ" => (volume : Measure UnitTorus)
local notation "K" => UnitTorusOperator
local notation "π₀" => Measure.prod (σ) (σ)

structure SampleProfile (μ : Measure Ω) (v : View n N θ) (x : UnitTorus) (ℓ ε : ℝ)
    (F : Ω → K) (Y : S → Cell n → Ω → ℝ) : Prop where
  measured : ∀ i, Measurable (fun p : (S) × Ω => v.localValue x (F p.2) i p.1)
  joint : ∀ i, Measurable (fun p : (S) × Ω => Y p.1 i p.2)
  integrable : ∀ i z, IntegrableOn (fun t => Y t i z) (patch (1/(n:ℝ)) ℓ 0) (π₀)
  point : ∀ t ∈ patch (1/(n:ℝ)) ℓ 0, ∀ i, Bill μ (fun z =>
    (π₀).real (patch (1/(n:ℝ)) ℓ 0) * v.localValue x (F z) i t - Y t i z) (ε/8)

structure Fitted (r : Regions UnitTorus μ) (H₀ : Set Ω) (x : UnitTorus) (C R g d₀ ε : ℝ)
    (cap H : ℝ) (hm : 4*L ≤ n) (v : View n N θ) (Z : Cell n → Ω → ℝ)
    (b : Response μ n (Directions l)) (F : Ω → K) (D : Ω → (Directions l) →L[ℝ] K) (s : Set Ω)
    (G T : Ω → K) where
  rowSource : Cell n → Ω → (Directions l) →L[ℝ] ℝ
  actual : b.D = Response.focused μ r H₀ x (C*Real.log N/n) (cap/8*g) rowSource
  ℓ : ℝ
  width : ℓ+1 ≤ C*Real.log N
  spread : 0 < (π₀).real (patch (1/(n:ℝ)) ℓ 0)
  field : S → Cell n → Ω → ℝ
  pointSource : S → Cell n → Ω → (Directions l) →L[ℝ] ℝ
  row : ∀ t, Row r.completed x (C*Real.log N/n) (allowance N θ*R/8) (field t)
  localField : ∀ i, Measurable[(inferInstance : MeasurableSpace (S)).prod
    (r.completed.info (closedBall (tile x i) (C*Real.log N/n)))]
    (fun p : (S) × Ω => field p.1 i p.2)
  localGradient : Response.JointForms r x (C*Real.log N/n)
    (fun t => Response.focused μ r H₀ x (C*Real.log N/n) (cap/8*g) (pointSource t))
  constant : Rectangle μ x (fun i j z =>
    b.D j z (b.basis i) - v.raw x (D z (b.basis i)) j) (g/N^6)
  paired : Rectangle μ x (fun i j z =>
    b.D j z (b.primitive i z) - v.raw x (D z (b.primitive i z)) j) ((g*H/N^6)/4)
  patches : PairTest r x (fun i z => b.Y i z - v.raw x (T z) i)
    (fun j z => v.raw x (G z) j) ((g*H/N^6)/4)
  ordinary : SampleProfile (μ.restrict s) v x ℓ ε F field
  applied : ApproxSlices (μ.restrict s) v x ℓ ε
    (fun z => D z (whirl hm b.Y Z b.basis b.primitive d₀ z))
    (fun t i z => Response.focused μ r H₀ x (C*Real.log N/n) (cap/8*g) (pointSource t) i z (whirl hm b.Y Z b.basis b.primitive d₀ z))
    (fun i z => b.D i z (whirl hm b.Y Z b.basis b.primitive d₀ z))
  remote : v.Exterior (μ.restrict s) (fun z =>
    F z + D z (whirl hm b.Y Z b.basis b.primitive d₀ z)) ℓ ε

variable {r : Regions UnitTorus μ} {hm : 4*L ≤ n} {v : View n N θ}
    {Z : Cell n → Ω → ℝ} {b : Response μ n (Directions l)}
    {cap H : ℝ} {F : Ω → K} {D : Ω → (Directions l) →L[ℝ] K} {s : Set Ω}

variable {G T : Ω → K} {P X : Ω → ℝ} {U : Ω → (Directions l) →L[ℝ] ℝ}


variable {H₀ : Set Ω}

def Fitted.data (d : Fitted r H₀ x C R g d₀ ε cap H hm v Z b F D s G T) (y : S)
    (h : b.Screened r H₀ x (C*Real.log N/n)) (hk : 0 ≤ cap) (hg : 0 < g)
    (hq : colours (depth N C)^2 ≤ allowance N θ)
    (hw : 2*(C*Real.log N/n) ≤ (depth N C:ℝ)/n)
    (hp : Price N θ C) (hlarge : 4096 ≤ allowance N θ) (hr₀ : 0 ≤ R)
    (hP : ∀ z, P z = View.constantEntry (G z))
    (hX : ∀ z, X z = View.constantEntry (T z))
    (hU : ∀ z V, U z V = View.constantEntry (D z V))
    (hrow : Row r.completed x (C*Real.log N/n) (allowance N θ*R/8) b.Y)
    (Y : Cell n → Ω → ℝ)
    (hy : Row r.completed x (C*Real.log N/n) (allowance N θ*R/8) Y)
    (ht : ∀ i, eLpNorm (fun z => Y i z - b.Y i z) 2 μ ≤ ENNReal.ofReal ((N^θ)⁻¹*R))
    (hcell : ∀ i, Measurable (fun z => v.cellMean d.ℓ x (F z) i) →
      Bill (μ.restrict s) (fun z => v.cellMean d.ℓ x (F z) i - Y i z) (ε/8))
    (hcenter : Integrable X μ ∧ ∫ z, X z ∂μ = 0)
    (he : ∀ k, v.a.ω (-k) = v.a.ω k)
    (hr : ∀ᵐ z ∂μ.restrict s,
      Seed.PreservesReal (F z + D z (whirl hm b.Y Z b.basis b.primitive d₀ z))) :
    SliceData r.completed x C R g d₀ ε cap H hm v y Z b F D s P X U := by
  let grad := fun t => Response.focused μ r H₀ x (C*Real.log N/n) (cap/8*g) (d.pointSource t)
  have hw₀ := (le_mul_of_one_le_left (show 0 ≤ C*Real.log N/n from
    div_nonneg hp.radius (by positivity)) (by norm_num : (1:ℝ) ≤ 2)).trans hw
  let core := (h.base d.actual (div_nonneg hk (by norm_num)) hg hq hw₀).inflate hk
  have hfull : ApproxSlices (μ.restrict s) v x d.ℓ ε F d.field Y :=
    ⟨d.ordinary.measured,d.ordinary.joint,d.ordinary.integrable,
      fun i => hcell i ((d.ordinary.measured i).stronglyMeasurable.integral_prod_left.measurable),
      d.ordinary.point⟩
  have ordinary := hfull.install d.spread hy.centered.measured
  have applied := Response.approx_action d.spread
    (d.localGradient.integrable (ℓ:=d.ℓ) (fun _ => Response.focused_small hk hg)) d.applied
  refine ⟨aperture n (C*Real.log N/n), Subtype.val, core,
    d.ℓ,d.width,d.spread,balance d.ℓ d.field Y,Response.balanceForm d.ℓ grad b.D,
    balance_row d.row hy d.spread d.ordinary.joint d.localField,
    h.balanced core hk d.actual d.spread d.localGradient,
    d.constant.derivative (P:=fun i _ => b.basis i) hU (fun _ => rfl),
   d.paired.derivative hU (fun _ => rfl),d.patches.coefficient h.sub hX hP hcenter
      (fun i => ⟨(hrow.centered.mem i).integrable (by norm_num),hrow.centered.mean i⟩),
    Y,hy.clipped hrow ht v y hp hr₀ hlarge hq hw,ordinary,applied,
   hr.mono (fun _ hz => v.no_imaginary he _ _ _ hz),d.remote.bill ?_ hr y⟩
  simp only [View.kernel,physicalHeatSmoothedKernel,ContinuousLinearMap.add_apply,
    inner_add_right,Complex.add_re]
  exact ordinary.kernel_meas.add applied.kernel_meas

end Critical.Tangent.FreeSum
