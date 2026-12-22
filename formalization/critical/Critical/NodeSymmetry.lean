import Critical.RecordReality
import Critical.NodeScales

/-! Reflection symmetry of the two Fourier multipliers. -/
noncomputable section
namespace Critical.Collar.Node
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 530000

variable {A B : Readout.Hamiltonian} {P R S : UnitTorusOperator}
  {t C L : ℝ} {f k : UnitTorusL2}

private theorem flip_coeff (x : UnitTorusL2) (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr (unitTorusL2Conjugation x) k =
      conj ((torusOperatorFourierBasis 1).repr x (-k)) := by
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,
    torusOperatorFourierBasis_apply,torusOperatorFourierBasis_apply,
    ← unitTorusL2Conjugation_inner,unitTorusL2Conjugation_mode,neg_neg]

private theorem reflect_multiplier (S : UnitTorusOperator) (a : ℝ → ℝ)
    (hs : ∀ u k, (torusOperatorFourierBasis 1).repr (S u) k =
      (a (massiveFrequency 1 k) : ℂ) * (torusOperatorFourierBasis 1).repr u k)
    (u : UnitTorusL2) : S (unitTorusL2Conjugation u) = unitTorusL2Conjugation (S u) := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  have he : massiveFrequency 1 (-k) = massiveFrequency 1 k := by
    simp [massiveFrequency,periodicFrequency,squareSum,gridPoint]
  rw [hs,flip_coeff,flip_coeff,hs,he,map_mul,Complex.conj_ofReal]

variable {c : ℝ} (s : Schedule c) (i j : ℕ)

theorem left_real (u : UnitTorusL2) :
    (s.data i).P (unitTorusL2Conjugation u) = unitTorusL2Conjugation ((s.data i).P u) :=
  reflect_multiplier _ (freeHeatSymbol ((s.r i)^2/2)) (Phalf_repr (s.hr i)) u

theorem middle_real (u : UnitTorusL2) :
    (s.data i).D₀ (unitTorusL2Conjugation u) = unitTorusL2Conjugation ((s.data i).D₀ u) :=
  reflect_multiplier _ (Dsymbol (s.r i) (s.d i)) (Dzero_repr (s.hd i) (s.sep i)) u

theorem symmetric (f g : UnitTorusL2) :
    ⟪(s.data i).W j f,unitTorusL2Conjugation g⟫_ℂ =
    ⟪f,unitTorusL2Conjugation ((s.data i).W j g)⟫_ℂ := by
  have hd (u v : UnitTorusL2) : ⟪u,(s.data i).D₀ v⟫_ℂ = ⟪(s.data i).D₀ u,v⟫_ℂ :=
    Dzero_inner (s.hd i) (s.sep i) u v
  simp only [Readout.Data.W,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply,inner_sub_left,inner_smul_left,map_sub,
    unitTorusL2Conjugation_smul,inner_sub_right,inner_smul_right,← hd,middle_real]

end Critical.Collar.Node
