import Critical.ClockAxisMode

/-! A calculus of real pointwise measurements along a fixed screened arc. -/
noncomputable section
namespace Critical.TwoLoop.Physical
open Shield.Alarm.Mass MeasureTheory Set

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} {a b : ℝ}
    {X Y X' Y' : ℝ → Z → ℝ}

structure Curve (a b : ℝ) (X Y : ℝ → Z → ℝ) : Prop where
  value : Nonempty (Moment a b X)
  slope : Nonempty (Moment a b Y)
  deriv : ∀ t ∈ Ioo a b, ∀ z, HasDerivAt (fun s => X s z) (Y t z) t

namespace Curve

def plus (x : Moment a b X) (y : Moment a b Y) :
    Moment a b (fun t z => X t z + Y t z) where
  bound := x.bound+y.bound
  nonneg := add_nonneg x.nonneg y.nonneg
  size t ht z := (abs_add_le _ _).trans (add_le_add (x.size t ht z) (y.size t ht z))
  meas _ ht := (x.meas _ ht).add (y.meas _ ht)
  cont z := (x.cont z).add (y.cont z)

def minus (x : Moment a b X) (y : Moment a b Y) :
    Moment a b (fun t z => X t z - Y t z) where
  bound := x.bound+y.bound
  nonneg := add_nonneg x.nonneg y.nonneg
  size t ht z := (abs_sub _ _).trans (add_le_add (x.size t ht z) (y.size t ht z))
  meas _ ht := (x.meas _ ht).sub (y.meas _ ht)
  cont z := (x.cont z).sub (y.cont z)

theorem add (h : Curve a b X Y) (k : Curve a b X' Y') :
    Curve a b (fun t z => X t z+X' t z) (fun t z => Y t z+Y' t z) :=
  ⟨⟨plus h.value.some k.value.some⟩,⟨plus h.slope.some k.slope.some⟩,
    fun t ht z => (h.deriv t ht z).add (k.deriv t ht z)⟩

theorem sub (h : Curve a b X Y) (k : Curve a b X' Y') :
    Curve a b (fun t z => X t z-X' t z) (fun t z => Y t z-Y' t z) :=
  ⟨⟨minus h.value.some k.value.some⟩,⟨minus h.slope.some k.slope.some⟩,
    fun t ht z => (h.deriv t ht z).sub (k.deriv t ht z)⟩

theorem scale (h : Curve a b X Y) (c : ℝ) :
    Curve a b (fun t z => c*X t z) (fun t z => c*Y t z) :=
  ⟨⟨h.value.some.scale c⟩,⟨h.slope.some.scale c⟩,
    fun t ht z => (h.deriv t ht z).const_mul c⟩

theorem mul (h : Curve a b X Y) (k : Curve a b X' Y') :
    Curve a b (fun t z => X t z*X' t z)
      (fun t z => Y t z*X' t z+X t z*Y' t z) :=
  ⟨⟨h.value.some.mul k.value.some⟩,
    ⟨plus (h.slope.some.mul k.value.some) (h.value.some.mul k.slope.some)⟩,
    fun t ht z => (h.deriv t ht z).mul (k.deriv t ht z)⟩

theorem sq (h : Curve a b X Y) :
    Curve a b (fun t z => (X t z)^2) (fun t z => 2*(X t z*Y t z)) := by
  convert h.mul h using 1
  · funext t z; ring
  · funext t z; ring

variable (μ) [IsProbabilityMeasure μ]

def averaged (x : Moment a b X) :
    Moment a b (fun t (_ : Z) => ∫ z, X t z ∂μ) where
  bound := x.bound
  nonneg := x.nonneg
  size t ht _ := by
    refine abs_integral_le_integral_abs.trans ?_
    have he := integral_mono (μ := μ) (x.int ht).abs (integrable_const x.bound) (x.size t ht)
    simpa only [integral_const,measureReal_univ_eq_one,one_smul] using he
  meas _ _ := measurable_const
  cont _ := x.mean_cont

theorem average (h : Curve a b X Y) :
    Curve a b (fun t (_ : Z) => ∫ z, X t z ∂μ) (fun t (_ : Z) => ∫ z, Y t z ∂μ) :=
  ⟨⟨averaged μ h.value.some⟩,⟨averaged μ h.slope.some⟩,
    fun _ ht _ => h.value.some.mean_deriv h.slope.some h.deriv ht⟩

theorem derivative (h : Curve a b X Y) {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt (fun s => ∫ z, X s z ∂μ) (∫ z, Y t z ∂μ) t :=
  h.value.some.mean_deriv h.slope.some h.deriv ht

end Curve
end Critical.TwoLoop.Physical

