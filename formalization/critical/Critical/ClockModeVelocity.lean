import Critical.ClockModeCurve

/-! The two- and three-slot velocity components are actual moments of the screened field. -/
noncomputable section
namespace Critical.TwoLoop.Physical
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 550000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {β : ℝ} {s : Setup β} {m : Method s} {valid : Course Z m → Prop}
    {v : Visit μ valid} (r : v.Retained) (j : ℕ)




variable {r j} {G : KineticMatrix} {i C D N K δ l u ω a d : ℝ}




open Return.Difference


variable {t : ℝ}





def readPart (m k : Grid 4) (f : ℂ →L[ℝ] ℝ) : UnitTorusOperator →L[ℝ] ℝ :=
  f.comp (((innerSL ℂ (torusOperatorMode 1 k)).comp
    (ContinuousLinearMap.apply ℂ UnitTorusL2 (torusOperatorMode 1 m))).restrictScalars ℝ)

def centered (m k : Grid 4) (V : UnitTorusOperator) (b : ℝ) :=
  Mass.coeff (V (torusOperatorMode 1 m) - (b:ℂ) • torusOperatorMode 1 m) k

def squared (m k : Grid 4) (V : UnitTorusOperator) (b : ℝ) :=
  ‖centered m k V b‖^2

def pairSlope (m k : Grid 4) (V D : UnitTorusOperator) (b h : ℝ) :=
  2*((centered m k V b).re*(centered m k D h).re) +
  2*((centered m k V b).im*(centered m k D h).im)

def sampleValue (r : v.Retained) (j : ℕ) (m k : Grid 4) (t : ℝ) (z : Z) :=
  squared m k (r.field j t z) (M r j m t)

def sampleSlope (r : v.Retained) (j : ℕ) (m k : Grid 4) (t : ℝ) (z : Z) :=
  pairSlope m k (r.field j t z) (r.velocity j t z) (M r j m t) (L r j m t)

def pairSpeed (r : v.Retained) (j : ℕ) (m k : Grid 4) (t : ℝ) :=
  ∫ z, sampleSlope r j m k t z ∂μ

def thirdSpeed (r : v.Retained) (j : ℕ) (k : Grid 4) (t : ℝ) :=
  ∫ z, (Y r j 0 t z - L r j 0 t)*sampleValue r j 0 k t z +
       (X r j 0 t z - M r j 0 t)*sampleSlope r j 0 k t z ∂μ

namespace Valid
variable (h : Valid r j)
include h
local notation "arc" => Curve (r.logRadius j) (r.logRadius (j+1))

theorem diagonalCurve (k : Grid 4) : arc (X r j k) (Y r j k) :=
  ⟨(h.moments k).1,(h.moments k).2,fun _ ht => h.deriv k ht⟩

theorem readCurve (m k : Grid 4) (f : ℂ →L[ℝ] ℝ) :
    arc (fun t z => readPart m k f (r.field j t z))
      (fun t z => readPart m k f (r.velocity j t z)) := by
  obtain ⟨B,hb,hu⟩ := h.bounded
  let t := radiusTime (r.logRadius (j+1))
  let C := Visit.Retained.fieldCost B t s.δ
  have ht : 0 < t := Mass.pos _
  have hδ := s.pos
  have hc : 0 ≤ C := by unfold C Visit.Retained.fieldCost; positivity
  let e := torusOperatorMode 1 m
  let g := readPart m k f
  refine ⟨⟨⟨‖g‖*C,by positivity,?_,?_,?_⟩⟩,
    ⟨⟨‖g‖*(C*(2*t)*C),by positivity,?_,?_,?_⟩⟩,?_⟩
  · intro u hs z
    rw [← Real.norm_eq_abs]
    exact (g.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (r.bound_field h.regular h.index hb hu hs z) (norm_nonneg _))
  · intro u hs
    exact f.measurable.comp ((innerSL ℂ (torusOperatorMode 1 k)).measurable.comp
      (r.measurable_field h.regular h.index hs e))
  · exact fun z => g.continuous.comp_continuousOn
      (r.field_cont h.regular h.index h.kinetic z)
  · intro u hs z
    rw [← Real.norm_eq_abs]
    refine (g.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    have hh := r.bound_field h.regular h.index hb hu hs z
    have ha := norm_connector v.p.a (r.upper_time hs)
    rw [Visit.Retained.velocity]
    exact (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul hh ha (norm_nonneg _) hc)) hh (norm_nonneg _) (by positivity))
  · intro u hs
    exact f.measurable.comp ((innerSL ℂ (torusOperatorMode 1 k)).measurable.comp
      (r.measurable_velocity h.regular h.index hs e))
  · exact fun z => g.continuous.comp_continuousOn
      (r.velocity_cont h.regular h.index h.kinetic z)
  · exact fun _ ht z => g.hasFDerivAt.comp_hasDerivAt _
      (r.field_deriv h.regular h.index h.kinetic ht z)

variable [IsProbabilityMeasure μ]

theorem centeredCurve (m k : Grid 4) (f : ℂ →L[ℝ] ℝ) :
    arc (fun t z => f (centered m k (r.field j t z) (M r j m t)))
      (fun t z => f (centered m k (r.velocity j t z) (L r j m t))) := by
  let c := f (Mass.coeff (torusOperatorMode 1 m) k)
  have he (V : UnitTorusOperator) (b : ℝ) :
      f (centered m k V b) = readPart m k f V - c*b := by
    unfold centered
    simp only [Mass.coeff,inner_sub_right,inner_smul_right,map_sub]
    change f _ - f ((b:ℂ)*Mass.coeff (torusOperatorMode 1 m) k) = f _ - c*b
    rw [← Complex.real_smul,map_smul,smul_eq_mul,mul_comm b]
    rfl
  simp_rw [he]
  exact (h.readCurve m k f).sub (((h.diagonalCurve m).average μ).scale c)

theorem powerCurve (m k : Grid 4) :
    arc (sampleValue r j m k) (sampleSlope r j m k) := by
  have he (z : ℂ) : ‖z‖^2 = z.re^2+z.im^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]; ring
  unfold sampleValue squared
  simp only [he]
  exact (h.centeredCurve m k Complex.reCLM).sq.add (h.centeredCurve m k Complex.imCLM).sq

theorem pair_deriv (m k : Grid 4) (ht : t ∈ Ioo (r.logRadius j) (r.logRadius (j+1))) :
    HasDerivAt (fun u => axisSpectrum r j u m k) (pairSpeed r j m k t) t :=
  (h.powerCurve m k).derivative μ ht

theorem third_deriv (k : Grid 4) (ht : t ∈ Ioo (r.logRadius j) (r.logRadius (j+1))) :
    HasDerivAt (fun u => Mass.component μ (r.field j u) k) (thirdSpeed r j k t) t := by
  have he := h.diagonalCurve 0
  exact ((he.sub (he.average μ)).mul (h.powerCurve 0 k)).derivative μ ht

end Valid
end Critical.TwoLoop.Physical

