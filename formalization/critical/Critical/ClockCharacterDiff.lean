import Critical.ClockCharacterMoment

/-! Factor the Fourier test into two opposite legs and keep the cosine cancellation. -/
noncomputable section
namespace Critical.TwoLoop.Physical.Character
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open Shield.Alarm.Mass.Force ShortTest Function
open scoped FixedMass InnerProductSpace Topology ComplexConjugate Classical
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 190000

variable {Z I : Type} [MeasurableSpace Z] [Fintype I] {μ : Measure Z} [IsProbabilityMeasure μ]
  {V D : Z → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x : ℝ}




def left (z : Ends (Fin 2)) : Pair := (z (0,false),z (1,true))
def right (z : Ends (Fin 2)) : Pair := (z (1,false),z (0,true))

theorem diagonal_read (x : ℝ) (k : Grid 4) (p : Pair) :
    read x (k,k) p = Projection.read x k p := by
  rw [read,Projection.scale]
  rfl

theorem twin_read (x : ℝ) (k m : Grid 4) (z : Ends (Fin 2)) :
    test x (twin m k) z = Projection.read x k (left z)*Projection.read x m (right z) := by
  rw [← diagonal_read,← diagonal_read]
  simp only [test,Fin.prod_univ_two,twin,Matrix.cons_val_zero,Matrix.cons_val_one,
    read,left,right,mul_inv]
  ring

theorem triple_read (x : ℝ) (k : Grid 4) (z : Ends (Fin 3)) :
    test x (triple k) z = Projection.read x k (z (0,false),z (1,true)) := by
  have he (z : Pair) : read x (0,0) z = 1 := (diagonal_read x 0 z).trans (Projection.read_zero x z)
  have hh (q : Pair) : Projection.read x k q = read x (k,k) q := (diagonal_read x k q).symm
  rw [hh,show read x (k,k) (z (0,false),z (1,true)) =
    read x (k,k) (z (0,false),z (1,true))*read x (0,0) (z (1,false),z (0,true))*
      read x (0,0) (z (2,false),z (2,true)) by rw [he _,he _,mul_one,mul_one]]
  rw [test,Fin.prod_univ_three,show triple k 0 = (k,0) from rfl,show triple k 1 = (0,k) from rfl,
    show triple k 2 = (0,0) from rfl]
  simp only [read,mul_inv]
  ring

def secondTest (x : ℝ) (k m : Grid 4) (z : Ends (Fin 2)) :=
  Projection.read x k (left z)*Projection.test x m (right z)
def zeroTest (x : ℝ) (k : Grid 4) (z : Ends (Fin 2)) :=
  Projection.test x k (left z)

def firstDiff (μ : Measure Z) (V : Z → UnitTorusOperator) (k : Grid 4) :=
  PairHeat.charge μ V - covariance μ V 0 k

def secondDiff (μ : Measure Z) (V : Z → UnitTorusOperator) (k m : Grid 4) :=
  covariance μ V 0 k - (covariance μ V m k + covariance μ V (-m) k)/2

theorem split_integral {T : Type} [MeasureSpace T]
    {f g h : T → ℂ} (hf : Integrable f) (hg : Integrable g) (hh : Integrable h) :
    (∫ z, f z - (g z + h z)/2) = (∫ z, f z) - ((∫ z, g z) + (∫ z, h z))/2 := by
  have hi : Integrable (fun z => (g z+h z)/2) := (hg.add hh).div_const _
  rw [integral_sub hf hi,integral_div,integral_add hg hh]

variable (h : Inputs V D a x) (hs : Stationary μ V x)
include h
theorem test_int (μ : Measure Z) [IsProbabilityMeasure μ] (k : I → Frequencies) :
    Integrable (fun z => test x k z * tensor μ V x z) volume := by
  letI : BorelSpace (Ends I) := ends_borel
  exact ((test_cont x k).mul (h.tensor_cont μ)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

include hs

theorem second_diff (m k : Grid 4) :
    (∫ z, secondTest x k m z * tensor μ V x z) = (secondDiff μ V k m : ℂ) := by
  have he (z : Ends (Fin 2)) :
      secondTest x k m z * tensor μ V x z =
      test x (twin 0 k) z * tensor μ V x z -
      (test x (twin m k) z * tensor μ V x z + test x (twin (-m) k) z * tensor μ V x z)/2 := by
    simp only [secondTest,Projection.test,twin_read]
    ring
  simp_rw [he]
  have hi := test_int h μ (twin m k)
  have hj := test_int h μ (twin (-m) k)
  rw [split_integral (test_int h μ (twin 0 k)) hi hj,pair_mass h hs,pair_mass h hs,pair_mass h hs]
  simp [secondDiff]

theorem first_diff (k : Grid 4) (he : covariance μ V 0 (-k) = covariance μ V 0 k) :
    (∫ z, zeroTest x k z * tensor μ V x z) = (firstDiff μ V k : ℂ) := by
  letI : BorelSpace (Ends (Fin 2)) := ends_borel
  have hu (z : Ends (Fin 2)) :
      zeroTest x k z * tensor μ V x z =
      PairHeat.pair μ V x z -
      (test x (twin 0 k) z * tensor μ V x z + test x (twin 0 (-k)) z * tensor μ V x z)/2 := by
    simp only [zeroTest,Projection.test,twin_read,Projection.read_zero,PairHeat.pair]
    ring
  simp_rw [hu]
  have hi := test_int h μ (twin 0 k)
  have hj := test_int h μ (twin 0 (-k))
  have hk := (PairHeat.pair_cont μ (PairHeat.limited h) x).integrable_of_hasCompactSupport
    (μ := volume) (HasCompactSupport.of_compactSpace _)
  rw [split_integral hk hi hj,pair_mass h hs,pair_mass h hs,PairHeat.pair_mass μ h,he]
  rw [firstDiff,Complex.ofReal_sub]
  ring

end Critical.TwoLoop.Physical.Character
