import Critical.AnnulusFreeSlices
import Critical.AnnulusFreeLedger

/-! Reconstruction of a pair of rows at the physical cutoff. Uniform
bills on the two local kernels suffice for the undisturbed scalar
reading, its variation, and both of their displacement costs. -/
noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory Metric FixedMass PAM4D
open scoped ENNReal FixedMass
local instance whirlRecordInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance whirlRecordVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 630000

variable {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n L : ℕ} [NeZero n] {N θ ℓ C R g d₀ m ε : ℝ} {x : UnitTorus}
local notation "S" => UnitTorus × UnitTorus
local notation "σ" => (volume : Measure UnitTorus)
local notation "K" => UnitTorusOperator
local notation "W" => C*Real.log N/n

structure Readings (r : Regions UnitTorus μ) (x : UnitTorus) (C R g d₀ m ε : ℝ)
    (hm : 4*L ≤ n) (v : View n N θ) (y : S) (Z : Cell n → Ω → ℝ)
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
  price : Bill μ (linear Finset.univ (v.coeff x y) (fun i z => uncut i z - b.Y i z))
    (allowance N θ^14*((N^θ)⁻¹*R)/2)
  ordinary : Slices (μ.restrict s) v x ℓ ε F glide.primary uncut
  applied : Slices (μ.restrict s) v x ℓ ε
    (fun z => D z (whirl hm b.Y Z b.basis b.primitive d₀ z))
    (fun t i z => glide.derivative t i z (whirl hm b.Y Z b.basis b.primitive d₀ z))
    (fun i z => b.D i z (whirl hm b.Y Z b.basis b.primitive d₀ z))
  reality : ∀ᵐ z ∂μ.restrict s,
    v.imagpart ℓ y (F z + D z (whirl hm b.Y Z b.basis b.primitive d₀ z)) = 0
  remote : Envelope (μ.restrict s) (fun z =>
    ‖v.distant ℓ y (F z + D z (whirl hm b.Y Z b.basis b.primitive d₀ z))‖) ε

variable {r : Regions UnitTorus μ} {hm : 4*L ≤ n} {v : View n N θ} {y : S}
    {Z : Cell n → Ω → ℝ} {b : Response μ n E}
    {F : Ω → K} {D : Ω → E →L[ℝ] K} {s : Set Ω}

def Readings.install (p : Readings r x C R g d₀ m ε hm v y Z b F D s)
    (hl : Clearance N θ C n L) (hr : 0 ≤ R)
    (hs : ∀ (k : Step L) (u : UnitTorus), L/(n:ℝ) ≤ dist u (u + displacement n k))
    (hu : ∀ (k : Step L) (u : UnitTorus), dist u (u + displacement n k) ≤ 2*(L:ℝ)/n) :
    Inspection r x C R g d₀ m ε hm v y Z b F D s := by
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
    p.ordinary.displaced p.applied y,?_,p.reality,p.remote⟩
  · exact Finset.measurable_sum _ fun i _ =>
      measurable_const.mul ((p.core.signal.centered.measured i).add (p.applied.measured_mean i))
  · change Measurable (fun q : (S) × Ω => ∑ i,
      (v.shifted x y q.1 i - v.coeff x y i) * a.kernel q.1 i q.2)
    simp_rw [h₀]
    exact p.ordinary.changed p.applied y
  · intro z
    simp only [Bias.point,h₀]
    exact p.ordinary.change_integrable p.applied y z
  · intro t ht i
    simp_rw [h₀]
    exact p.ordinary.pair p.applied ht i

end Critical.Tangent.FreeSum
