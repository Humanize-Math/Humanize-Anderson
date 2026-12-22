import Critical.LoopJetBound

/-! Regularity of individual Fourier modes at nearby cutoff scales. -/
noncomputable section
namespace Critical.TwoLoop.Return
open Filter MeasureTheory Set FixedMass PAM4D
open scoped Topology ContDiff ComplexConjugate
set_option maxHeartbeats 320000
local notation "X" => Coordinates 4
variable (m : UnitTorusMollifier)

open Modes

theorem shift_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f' : ℝ → E}
    (h : ∀ ε : ℝ, HasDerivAt (fun u => f (ε * Real.exp (-u))) (f' ε) 0)
    (ε t : ℝ) :
    HasDerivAt (fun u => f (ε * Real.exp (-u))) (f' (ε * Real.exp (-t))) t := by
  have hh := h (ε * Real.exp (-t))
  have hd := hh.scomp_of_eq t ((hasDerivAt_id' t).sub_const t) (sub_self t).symm
  simp only [one_smul,Function.comp_def,mul_assoc,← Real.exp_add,show ∀ x : ℝ,
    -t + -(x-t) = -x by intro;ring] at hd
  exact hd

theorem transform_line (ε : ℝ) (k : Grid 4) :
    Continuous (fun t => transform m ((ε * Real.exp (-t)) • periodicFrequency 1 k)) := by
  refine continuous_iff_continuousAt.mpr fun t => HasDerivAt.continuousAt (f' := transformChange m ((ε * Real.exp (-t)) • periodicFrequency 1 k)) ?_
  refine shift_deriv (f := fun u => transform m (u • periodicFrequency 1 k))
    (f' := fun u => transformChange m (u • periodicFrequency 1 k)) ?_ ε t
  intro u
  simpa only [smul_smul,mul_comm (Real.exp _)] using transform_derivative m
    (u • periodicFrequency 1 k)

theorem change_line (ε : ℝ) (k : Grid 4) :
    Continuous (fun t => change m (ε * Real.exp (-t)) k) := by
  obtain ⟨a,b,K,_,he⟩ := signed m
  simp only [change,flow,transformChange_eq m he]
  exact (continuous_const.mul (Complex.continuous_re.comp (transform_line m ε k))).mul
    (Complex.continuous_re.comp (continuous_const.mul ((transform_line a ε k).sub (transform_line b ε k))))

theorem change_at (ε t : ℝ) (k : Grid 4) :
    HasDerivAt (fun u => covariance m (ε * Real.exp (-u)) k)
      (change m (ε * Real.exp (-t)) k) t :=
  shift_deriv (f := fun u => covariance m u k) (f' := fun u => change m u k)
    (fun u => change_derivative m u k) ε t

theorem jet_at (ε τ t : ℝ) (Q : KineticMatrix) (k : Grid 4) :
    HasDerivAt (fun u => lattice m (ε * Real.exp (-u)) τ Q k)
      (jet m (ε * Real.exp (-t)) τ Q k) t :=
  shift_deriv (f := fun u => lattice m u τ Q k) (f' := fun u => jet m u τ Q k)
    (fun u => jet_derivative m u τ Q k) ε t

def lineBound (m : UnitTorusMollifier) (ε : ℝ) (k : Grid 4) :=
  covariance m (ε * Real.exp (-(-1:ℝ))) k +
    ∫ t in (-1:ℝ)..1, |change m (ε * Real.exp (-t)) k|

theorem line_bound (ε : ℝ) (k : Grid 4) {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) :
    covariance m (ε * Real.exp (-t)) k ≤ lineBound m ε k := by
  have hc := change_line m ε k
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u (_ : u ∈ uIcc (-1:ℝ) t) => change_at m ε u k) (hc.intervalIntegrable _ _)
  rw [lineBound,add_comm]
  apply sub_le_iff_le_add.mp
  rw [← he]
  refine (le_abs_self _).trans ((intervalIntegral.abs_integral_le_integral_abs ht.1).trans ?_)
  exact intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
    (.of_forall fun _ => abs_nonneg _) (hc.abs.intervalIntegrable _ _)

end Critical.TwoLoop.Return
