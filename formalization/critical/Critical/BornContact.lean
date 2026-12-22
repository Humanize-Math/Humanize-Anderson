import Critical.BornPair
import Critical.WardReading
import Critical.ContactFourier

/-! Identification of the operator polynomial with the random
diagonal values whose moments were computed in frequency space.
The coefficient of the scalar correction is fixed by the same
short inverse as the two Green factors of the cubic term. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance bornContactFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 230000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) (k : Grid 4)
local notation "μ" => (P : Measure Ω)
open TwoLoop.Return

local notation "I" => Grid 4
variable {Q : KineticMatrix} {τ N K a c : ℝ} {p : TwoLoop.Endpoint}
open Shield.Alarm.Mass
open RealAxis RealAxis.HeatSymbol

def freeNoise (g : ℝ) (z : Ω) : UnitTorusOperator :=
  (g:ℂ) • torusMultiplication (φ.sample W i.ε z)

def massDrift (c : ℝ) : UnitTorusOperator := ((c-1:ℝ):ℂ) • 1

theorem poly_probe (h : matrixCube Q (1/8)) (ht : 0 < τ) (g c : ℝ) (z : Ω) :
    let K := Shield.Alarm.Mass.green (matrixHeat Q h) τ
    ⟪torusOperatorMode 1 k,
      Born.polynomial K (freeNoise φ W i g z) (massDrift c) (torusOperatorMode 1 k)⟫_ℂ =
      diagValue φ W i h τ g (g^2) c k z := by
  intro K
  let Y := torusMultiplication (φ.sample W i.ε z)
  have hy : ∀ u v, ⟪u,Y v⟫_ℂ = ⟪Y u,v⟫_ℂ := torusMultiplication_symmetric _
    (fun x => Complex.conj_eq_iff_im.mpr (φ.sample_real W i.ε z x))
  have hk : ∀ u v, ⟪u,K v⟫_ℂ = ⟪K u,v⟫_ℂ :=
    fun u v => ((matrixHeat Q h).sym_short _ u v).symm
  have he : K (torusOperatorMode 1 k) = (greenAt Q τ k : ℂ) • torusOperatorMode 1 k := by
    unfold K Shield.Alarm.Mass.green
    rw [shortGreen_mode,time,neg_neg,Real.exp_log (Real.sqrt_pos.mpr ht),Real.sq_sqrt ht.le]
    rfl
  have hh := Born.polynomial_pair Y K _ g (c-1) _ hy hk he
    ((torusOperatorMode_orthonormal 1).norm_eq_one k)
  unfold Y at hh
  rw [ξ_entry,sub_self] at hh
  exact hh

end Critical.Trajectory.FirstContact.Outer
