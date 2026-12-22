import Critical.ClockBirthKernel

/-! The explicit deterministic subtractions are uniformly bounded at birth. -/
noncomputable section
namespace Critical.TwoLoop.Physical.Character
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open Shield.Alarm.Mass.Force ShortTest Function
open scoped FixedMass InnerProductSpace Topology ComplexConjugate Classical
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 350000


open Quadrature Return.Difference

variable {G : KineticMatrix} {k : Grid 4} {x : ℝ}



variable {D E : KineticMatrix} {a b d t : ℝ}



theorem direct_null (G : KineticMatrix) (t : ℝ) (m k : Grid 4) :
    direct G 0 t 0 m k = 1 := by
  simp [direct,arg,matrixForm]

theorem constant_null (G : KineticMatrix) (t : ℝ) (k : Grid 4) :
    constantTerm G 0 t 0 k = 0 := by
  simp [constantTerm,Quadrature.profile,arg,matrixForm]

theorem angle_null (G : KineticMatrix) (t : ℝ) (k m : Grid 4) :
    angleTerm G 0 t 0 k m = 0 := by
  rw [angleTerm,jet,direct_null,direct_null,direct_null]
  ring

theorem third_null (hG : matrixCube G (1/8)) (t : ℝ) (k : Grid 4) :
    |thirdTerm G 0 t 0 k| ≤ 6 := by
  have he : |scaled (baseRaw G k) (radiusTime t)| ≤ 6 := by
    apply interval zero_le_one le_rfl (by norm_num)
    intro q hq
    have hh := abs_le.mp (e_bound (arg_nonneg hG (mul_pos hq.1 (Mass.pos t)) k) one_le_two)
    rw [baseRaw,abs_le]
    constructor <;> linarith only [hh]
  have hw : gauss G (radiusTime t) (1/2) k ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
      (arg_nonneg hG (Mass.pos _) _))
  rw [thirdTerm,scaled_raw,zero_mul,add_zero,show axisValue (0:KineticMatrix) k = 0 by
    simp [axisValue,matrixForm],zero_mul,add_zero,abs_mul,
      abs_of_pos (show 0 < gauss G (radiusTime t) (1/2) k from Real.exp_pos _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) hw).trans he

theorem free_bounds (hG : matrixCube G (1/8)) (hs : ∀ i j, G i j = G j i)
    (hD : ∀ i j, |D i j| ≤ 2) (hb : |b| ≤ 2)
    (t : ℝ) (ht : radiusTime t ≤ 1) (k : Grid 4) :
    |constantTerm G D t b k| ≤ 42 ∧
    (∀ i j, |angleTerm G D t b k (direction i j)| ≤ 4000000000000) ∧
    |thirdTerm G D t b k| ≤ 2006 := by
  have he : ∀ i j, |D i j-(0:KineticMatrix) i j| ≤ 2 := by simpa using hD
  have hm : |b-0| ≤ 2 := by simpa using hb
  have hh := constant_change hG zero_le_two he hm k t
  rw [constant_null,sub_zero] at hh
  refine ⟨by linarith only [hh],?_,?_⟩
  · intro i j
    have hu := angle_change hG hs zero_le_two he hm k t ht i j
    rw [angle_null,sub_zero] at hu
    linarith only [hu]
  · have hu := third_change hG zero_le_two he hm k t
    linarith only [hu,abs_sub_abs_le_abs_sub (thirdTerm G D t b k) (thirdTerm G 0 t 0 k),
      third_null hG t k]

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
  {V U : Z → UnitTorusOperator} {α : RealAxis.HeatSymbol} {H N : ℝ}

theorem birth_raw (hG : matrixCube G (1/8)) (hx : radiusTime x ≤ 1)
    (h : Inputs V U α x) (hs : Stationary μ V x)
    (he : ∀ k, covariance μ V 0 (-k) = covariance μ V 0 k)
    (hb₂ : Bounds (tensor (I := Fin 2) μ V x) x a)
    (hb₃ : Bounds (tensor (I := Fin 3) μ V x) x b) (k : Grid 4) :
    |first μ V G x k| ≤ a ∧
    (∀ i j, |second μ V G x k (direction i j)| ≤ a) ∧
    |third μ V G x k| ≤ b := by
  have hp := Mass.pos x
  have hd : 0 < Stable.damp G k x := Real.exp_pos _
  have hv : 0 ≤ axisValue G k := form_nonneg hG _
  constructor
  · have hh := hb₂.first hG k
    rw [first_diff h hs k (he k),Complex.norm_real,Real.norm_eq_abs] at hh
    rw [first,abs_div,abs_of_pos hp,div_le_iff₀ hp,abs_mul,
      abs_of_pos (by positivity : 0 < Stable.damp G k x/(1+axisValue G k))]
    exact hh.trans_eq (mul_comm _ _)
  constructor
  · intro i j
    have hh := hb₂.second hG hx k i j
    rw [second_diff h hs,Complex.norm_real,Real.norm_eq_abs] at hh
    rw [second,abs_div,abs_of_pos hp,div_le_iff₀ hp,abs_mul,abs_of_pos hd]
    exact hh.trans_eq (mul_comm _ _)
  · have hh := hb₃.third hG k
    rw [triple_mass h hs,Complex.norm_real,Real.norm_eq_abs] at hh
    rw [third,abs_div,abs_of_pos hp,div_le_iff₀ hp,abs_mul,
      abs_of_pos (show 0 < gauss G (radiusTime x) (1/2) k from Real.exp_pos _)]
    exact hh.trans_eq (mul_comm _ _)

end Critical.TwoLoop.Physical.Character
