import PaperAlignment.SingleWaveControl

/-! Complex symmetry, as opposed to self-adjointness, is preserved by
the imaginary damping. This allows real quadratic tests to detect the
mixed entries and the complex diagonal. -/
noncomputable section
namespace Critical.Readout.WaveControl
open Filter MeasureTheory Finset FixedMass PAM4D Absolute Modes Collar.Node
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance singleWaveSymmetryFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {Ω : Type} [MeasurableSpace Ω] {μ : ProbabilityMeasure Ω}
  {c : ℝ} {s : Schedule c} {r : Rates s.budget} {i : ℕ}
  {K : Ω → Fourier} {A : Ω → Hamiltonian}
local notation "C" => unitTorusL2Conjugation

def Transpose (T : Operator) : Prop :=
  ∀ u v, ⟪u,T v⟫_ℂ = ⟪C v,T (C u)⟫_ℂ

theorem grid_transpose (b : Sample Ω) (ω : Ω) (he : Reflects (b.A ω))
    (s : Schedule c) (i j k : ℕ) {T : Operator}
    (hT : IsDomainInverse (grid (s.data i) (s.scalar i) (b.A ω) j k) T) :
    Transpose T := by
  let L := grid (s.data i) (s.scalar i) (b.A ω) j k
  have ha (u v : UnitTorusDomain) :
      ⟪b.A ω u,C (v:UnitTorusL2)⟫_ℂ = ⟪(u:UnitTorusL2),C (b.A ω v)⟫_ℂ := by
    rw [←he]
    exact b.symmetric ω u (unitTorusDomainConjugation v)
  have hb (u v : UnitTorusL2) :
      ⟪addend s i j u,C v⟫_ℂ = ⟪u,C (addend s i j v)⟫_ℂ := by
    rw [←real_addend,ContinuousLinearMap.adjoint_inner_right]
  have hc (u v : UnitTorusL2) :
      ⟪(k:ℂ) • scalarStep (s.scalar i) u,C v⟫_ℂ =
        ⟪u,C ((k:ℂ) • scalarStep (s.scalar i) v)⟫_ℂ := by
    simp only [scalarStep,ContinuousLinearMap.neg_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply,inner_smul_left,inner_neg_left,
      unitTorusL2Conjugation_smul,map_neg,inner_smul_right,inner_neg_right]
  have ht (u v : UnitTorusDomain) :
      ⟪L u,C (v:UnitTorusL2)⟫_ℂ = ⟪(u:UnitTorusL2),C (L v)⟫_ℂ := by
    unfold L
    rw [grid_apply,grid_apply,map_add,map_add,inner_add_left,inner_add_left,
      inner_add_right,inner_add_right,ha,hc]
    exact congrArg (fun z => _ + (z + _)) (hb u v)
  intro u v
  have h := ht ⟨T (C u),hT.inDomain (C u)⟩ ⟨T v,hT.inDomain v⟩
  unfold L at h
  rw [hT.apply_inverse,hT.apply_inverse] at h
  change ⟪C u,C (T v)⟫_ℂ = ⟪T (C u),C v⟫_ℂ at h
  rw [inner_unitTorusL2Conjugation] at h
  apply (starRingEnd ℂ).injective
  exact h.trans (by rw [inner_conj_symm])

theorem Transpose.sub {S T : Operator} (hS : Transpose S) (hT : Transpose T) :
    Transpose (S-T) := by
  intro u v
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.sub_apply,inner_sub_right,
    inner_sub_right,hS u v,hT u v]

def read (u v : UnitTorusL2) (T : Operator) := (⟪u,T v⟫_ℂ).re

theorem read_sub (u v : UnitTorusL2) (S T : Operator) :
    read u v S - read u v T = read u v (S-T) := by
  rw [read,read,read,ContinuousLinearMap.sub_apply,inner_sub_right,Complex.sub_re]

theorem read_le {u v : UnitTorusL2} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (T : Operator) :
    |read u v T| ≤ ‖T‖ := by
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm u (T v)).trans ?_)
  exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans
    ((T.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) hv))

end Critical.Readout.WaveControl
