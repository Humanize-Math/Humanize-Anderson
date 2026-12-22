import PaperAlignment.SingleWaveCorner
import PaperAlignment.SingleEvaluation
import PaperAlignment.WaveProbe

/-! The two heat factors are retained on the test vectors, so this
identity works equally well when they have different eigenvalues. -/
noncomputable section
namespace Critical.Readout.WaveControl
open Filter MeasureTheory Finset FixedMass PAM4D Absolute Modes Collar.Node
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance singleWaveWoodFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 230000

variable {Ω : Type} [MeasurableSpace Ω] {μ : ProbabilityMeasure Ω}
  {c : ℝ} {s : Schedule c} {r : Rates s.budget} {i : ℕ}
  {K : Ω → Fourier} {A : Ω → Hamiltonian}

open Waves
variable (x : WaveControl r i μ K A) {u v : UnitTorusL2}

local notation "p" => (s.data i)

theorem Pair.smooth (q : Pair u v) (s : Schedule c) (i : ℕ) :
    Pair ((s.data i).P u) ((s.data i).P v) := by
  have hh (w : UnitTorusL2) (hw : ‖w‖ ≤ 1) : ‖(s.data i).P w‖ ≤ 1 :=
    ((s.data i).P.le_opNorm _).trans ((mul_le_of_le_one_right (norm_nonneg _) hw).trans (s.contract i))
  refine ⟨hh u q.1,hh v q.2.1,?_⟩
  rcases q.2.2 with he | ⟨hu,hv⟩
  · exact Or.inl (congrArg _ he)
  · exact Or.inr ⟨(left_real s i u).symm.trans (congrArg _ hu),
      (left_real s i v).symm.trans (congrArg _ hv)⟩

theorem wood_good (q : Pair u v) (j : ℕ) (hj : j ∈ range s.n) (ω : Ω) (hω : ω ∉ x.bad) :
    |read u v (damped p j (K ω)) -
      read ((p).P u) ((p).P v) (x.original (j+1) ω)| ≤
        (p).sampleLip * r.tolerance i := by
  obtain ⟨U,V,he,hu,hv,hi,hb⟩ := x.good ω hω
  have h : (∀ w, (⟪((p).P*V*(p).P) w,w⟫_ℂ).im = 0) ∧
      ‖(p).X (K ω) - (p).P*V*(p).P‖ ≤ r.tolerance i := by
    rw [he]
    exact ReadoutHeat.good (s.hr i) hu hv hb
  have h₁ := (p).nodes ((p).realX (K ω))
  have h₂ := (p).nodes h.1
  have hz : IsDomainInverse (grid p (s.scalar i) (x.left.A ω) (j+1) 0)
      (x.original (j+1) ω) :=
    ((x.ends.left_aux j hj).regular 0 (Nat.zero_le _) ω).some.resolved_spec.1
  have hs := wood_on_inverse hi hz (grid_zero p (s.scalar i) (x.left.A ω) (j+1))
    (Ring.mul_inverse_cancel _ ((p).W_unit j hj)) (Ring.inverse_mul_cancel _ ((p).W_unit j hj))
    (h₂.unit j hj)
  have he' : read u v ((p).P * x.original (j+1) ω * (p).P) =
      read ((p).P u) ((p).P v) (x.original (j+1) ω) := by
    change (⟪u,(p).P (x.original (j+1) ω ((p).P v))⟫_ℂ).re = _
    rw [show ∀ z, ⟪u,(p).P z⟫_ℂ = ⟪(p).P u,z⟫_ℂ from Phalf_inner (s.hr i) u]
    rfl
  rw [damped,((p).paper_inverse _ _ hj).2,←he',←hs,read_sub]
  refine (read_le q.1 q.2.1 _).trans ((wood_lipschitz (h₁.bound j hj)
    (h₁.unit j hj) (h₂.unit j hj) (h₁.inverse j hj) (h₂.inverse j hj)).trans ?_)
  exact mul_le_mul (le_mul_of_one_le_left (by positivity)
    (Real.one_le_exp_iff.mpr (sq_nonneg _))) h.2 (norm_nonneg _) (by unfold Data.sampleLip; positivity)

theorem crude (q : Pair u v) (j : ℕ) (hj : j ∈ range s.n) (y : Fourier) :
    |read u v (damped p j y)| ≤ (p).sampleBound := by
  have h := (p).nodes ((p).realX y)
  rw [damped,((p).paper_inverse _ _ hj).2]
  refine (read_le q.1 q.2.1 _).trans ((wood_bound (h.bound j hj) (h.inverse j hj)).trans ?_)
  exact le_mul_of_one_le_left (by unfold Data.A Data.B; have := (p).mpos; positivity)
    (Real.one_le_exp_iff.mpr (sq_nonneg _))

end Critical.Readout.WaveControl
