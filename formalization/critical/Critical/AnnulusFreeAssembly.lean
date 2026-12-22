import Critical.AnnulusFreePay
import Critical.AnnulusFreeApprox

/-! A localized collection of physical responses. The spatial weights
are computed using the two heat columns and the kinetic tensor. -/
noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory Metric FixedMass RealAxis Filter
open scoped ENNReal FixedMass
local instance annularCostPhysicalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 440000

variable {Ω α : Type*} [Fintype α] [MeasurableSpace Ω] {μ : Measure Ω}
  {r : Regions UnitTorus μ} {x : UnitTorus}
  {n L : ℕ} [NeZero n] {N θ C R g m : ℝ} {hm : 4*L ≤ n}

structure Localized (r : Regions UnitTorus μ) (α : Type*) [Fintype α] (x : UnitTorus)
    (N θ C R g m : ℝ) (n : ℕ) [NeZero n] where
  Y : Cell n → Ω → ℝ
  Z : Cell n → Ω → ℝ
  G : α → Cell n → Ω → ℝ
  H : α → Cell n → Ω → ℝ
  d : α → ℝ
  e : α → ℝ
  d₀ : ℝ
  shift : α → Cell n
  close : ∀ i, ‖unitScreeningGridCentre n (shift i)‖ ≤ C*Real.log N/n
  count : (Fintype.card α:ℝ) ≤ allowance N θ
  signal : Row r x (C*Real.log N/n) (allowance N θ*R) Y
  noise : Row r x (C*Real.log N/n) (allowance N θ) Z
  direct : ∀ a, Row r x (C*Real.log N/n) (allowance N θ*g) (G a)
  conj : ∀ a, Row r x (C*Real.log N/n) (allowance N θ*(R*g)) (H a)
  mass : ∑ a, d a = d₀
  covariance : ∑ a, e a = m/2
  slope : g/8 ≤ |d₀|
  dsmall : ∀ a, |d a| ≤ allowance N θ*g
  esmall : ∀ a, |e a| ≤ allowance N θ*(R*g)

structure View (n : ℕ) (N θ : ℝ) where
  a : HeatSymbol
  w : ℝ
  old : ℝ
  positive : 0 < w
  active : 0 < old
  spans : 2*old ≤ w^2
  small : w^2 ≤ 1
  spacing : 1/(n:ℝ) ≤ w
  dilation : N^θ/2 ≤ (n:ℝ)*w

def View.beam (v : View n N θ) (x y : UnitTorus) (i : Cell n) :=
  Weight.profile v.positive v.active v.spans v.small v.a y (tile x i)

def View.coeff (v : View n N θ) (x : UnitTorus) (y : UnitTorus × UnitTorus) :=
  Weight.pair v.w (v.beam x y.1) (v.beam x y.2)

def Localized.read (u : Localized r α x N θ C R g m n)
    (hm : 4*L ≤ n) (v : View n N θ) (y : UnitTorus × UnitTorus) (z : Ω) : ℝ :=
  let f := v.coeff x y
  linear Finset.univ f u.Y z + u.d₀⁻¹ * changes hm
    (fun a => Weight.moved f (u.shift a)) u.Y u.Z u.G u.H u.d u.e z

def Price (N θ C : ℝ) := Weight.Affordable N θ C Weight.profile_bound.choose

theorem price (ht : 0 < θ) (hc : 0 ≤ C) : ∀ᶠ N in atTop, Price N θ C :=
  Weight.affordable _ ht hc

def Localized.install (u : Localized r α x N θ C R g m n)
    (hm : 4*L ≤ n) (v : View n N θ) (y : UnitTorus × UnitTorus)
    (hp : Price N θ C) (hw : (2:ℝ)*L ≤ N^(θ/2)) :
    Trial r α x N θ C R g m hm := by
  let D := Weight.profile_bound.choose
  have hb (z : UnitTorus) : Weight.Controlled v.w (v.beam x z) D :=
    Weight.profile_bound.choose_spec.2 v.positive v.active v.spans v.small v.a v.spacing x z
  have h := Weight.amount (hm:=hm) hp v.positive v.dilation hw
    Weight.profile_bound.choose_spec.1 (hb y.1) (hb y.2)
  exact ⟨u.Y,u.Z,u.G,u.H,u.d,u.e,u.d₀,v.coeff x y,
    fun a => Weight.moved (v.coeff x y) (u.shift a),u.count,u.signal,u.noise,u.direct,u.conj,
    h.1,fun a => h.2.1 (u.shift a),fun a => h.2.2.1 _ (u.close a),h.2.2.2,
    u.mass,u.covariance,u.slope,u.dsmall,u.esmall⟩

theorem localized_represents (hm : 4*L ≤ n) (v : View n N θ) (y : UnitTorus × UnitTorus)
    (hp : Price N θ C) (hw : (2:ℝ)*L ≤ N^(θ/2)) {α : Type} [Fintype α]
    (u : ∀ x, Localized r α x N θ C R g m n)
    (h : Measurable (fun p : UnitTorus × Ω => (u p.1).read hm v y p.2))
    {X : Ω → ℂ} {s : Set Ω} {H : ℝ} {D : Ω → ℝ}
    (hD : Bill (μ.restrict s) D H)
    (he : ∀ᵐ z ∂μ.restrict s, ‖X z - ((∫ t, (u t).read hm v y z : ℝ):ℂ)‖ ≤ D z) :
    Represents r N θ C R g m H hm X s :=
  ⟨α,inferInstance,fun t => (u t).install hm v y hp hw,h,D,hD,he⟩

end Critical.Tangent.FreeSum
