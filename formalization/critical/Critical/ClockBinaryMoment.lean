import Critical.ClockLinearTests

/-! The second diagonal channel in the crossed binary contraction. -/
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




namespace Diagonal

def slot (k : Grid 4) : Fin 2 → Frequencies := ![(k,k),(0,0)]
def edge (z : Ends (Fin 2)) : Pair := (z (0,false),z (0,true))
def difference (μ : Measure Z) (V : Z → UnitTorusOperator) (k : Grid 4) :=
  PairHeat.charge μ V - mixedPair μ V k
def flip (x : ℝ) (k : Grid 4) (z : Ends (Fin 2)) :=
  Projection.test x k (edge z)

theorem read_slot (x : ℝ) (k : Grid 4) (z : Ends (Fin 2)) :
    test x (slot k) z = Projection.read x k (edge z) := by
  simp only [test,Fin.prod_univ_two,slot,Matrix.cons_val_zero,Matrix.cons_val_one,
    diagonal_read,Projection.read_zero,mul_one,edge]

theorem flip_cont (x : ℝ) (k : Grid 4) : Continuous (flip x k) :=
  (Projection.test_cont k x).comp
    ((continuous_apply (0,false)).prodMk (continuous_apply (0,true)))

def diagonal (V : Z → UnitTorusOperator) (k : Grid 4) (z : Z) :=
  (⟪torusOperatorMode 1 k,V z (torusOperatorMode 1 k)⟫_ℂ).re

omit [MeasurableSpace Z] in
theorem diag_real (hv : ∀ z (f g : UnitTorusL2), ⟪V z f,g⟫_ℂ = ⟪f,V z g⟫_ℂ) (k : Grid 4) (z : Z) :
    sample V (k,k) z = (diagonal V k z:ℂ) := by
  let u := torusOperatorMode 1 k
  have he : conj ⟪u,V z u⟫_ℂ = ⟪u,V z u⟫_ℂ := (inner_conj_symm _ _).trans (hv z _ _)
  have hi := congrArg Complex.im he
  rw [Complex.conj_im] at hi
  simp only [sample,torusOperatorKernelCoeff,torusOperatorFourierBasis_apply]
  apply Complex.ext
  · rfl
  · rw [Complex.ofReal_im]
    change (⟪u,V z u⟫_ℂ).im = 0
    linarith only [hi]

variable (h : Inputs V D a x) (hr : Mean.Preserves V)
include h

theorem mixed_real (μ : Measure Z) [IsProbabilityMeasure μ] (k : Grid 4) :
    c₂ μ V (k,k) (0,0) = (mixedPair μ V k:ℂ) ∧
    mixedPair μ V k = (∫ z, diagonal V k z * diagonal V 0 z ∂μ) -
      (∫ z, diagonal V k z ∂μ)*(∫ z, diagonal V 0 z ∂μ) := by
  simp only [mixedPair,c₂,uvOrderedCumulant_two,Matrix.cons_val_zero,Matrix.cons_val_one,
    diag_real h.symm,← Complex.ofReal_mul,integral_complex_ofReal,← Complex.ofReal_sub,Complex.ofReal_re,and_self]

include hr in
theorem even (μ : Measure Z) [IsProbabilityMeasure μ] (k : Grid 4) :
    mixedPair μ V (-k) = mixedPair μ V k := by
  have he : sample V (-k,-k) = sample V (k,k) := by
    funext z
    have hh := inner_unitTorusL2Conjugation (torusOperatorMode 1 k) (V z (torusOperatorMode 1 k))
    rw [hr z,unitTorusL2Conjugation_mode] at hh
    change sample V (-k,-k) z = conj (sample V (k,k) z) at hh
    rw [hh,diag_real h.symm,Complex.conj_ofReal]
  simp only [mixedPair,c₂,he]

theorem moment (μ : Measure Z) [IsProbabilityMeasure μ] (k : Grid 4) :
    (∫ z, test x (slot k) z * tensor μ V x z) = (mixedPair μ V k:ℂ) := by
  rw [← tested_cumulant h μ (slot k)]
  have he : (fun i => sample V (slot k i)) = ![sample V (k,k),sample V (0,0)] := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  exact (mixed_real h μ k).1

include hr in
theorem projected (k : Grid 4) :
    (∫ z, flip x k z * tensor μ V x z) = (difference μ V k : ℂ) := by
  letI : BorelSpace (Ends (Fin 2)) := ends_borel
  have hu (z : Ends (Fin 2)) :
      flip x k z * tensor μ V x z =
      PairHeat.pair μ V x z -
      (test x (slot k) z * tensor μ V x z + test x (slot (-k)) z * tensor μ V x z)/2 := by
    simp only [flip,Projection.test,read_slot,PairHeat.pair,Projection.read_zero]
    ring
  simp_rw [hu]
  have hi := (PairHeat.pair_cont μ (PairHeat.limited h) x).integrable_of_hasCompactSupport
    (μ := volume) (HasCompactSupport.of_compactSpace _)
  rw [split_integral hi (test_int h μ (slot k)) (test_int h μ (slot (-k))),
    PairHeat.pair_mass μ h,moment h μ,moment h μ,even h hr μ]
  rw [difference,Complex.ofReal_sub]
  ring

end Diagonal
end Critical.TwoLoop.Physical.Character
