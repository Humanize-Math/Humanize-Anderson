import Critical.TransitFreezeOrigin

noncomputable section
namespace Critical.Shield.Method.Vary.Lens
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open Trajectory.FirstContact RealAxis.HeatSymbol
open scoped FixedMass NNReal InnerProductSpace
local instance transitFreezeJetInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 240000
set_option maxRecDepth 4096


namespace Pin

private theorem inverse_at {p : ℝ → Operator} {D : Operator}
    (hu : IsUnit (p 0)) (h : HasDerivAt p D 0) :
    HasDerivAt (fun t => Ring.inverse (p t))
      (-(Ring.inverse (p 0) * D * Ring.inverse (p 0))) 0 := by
  obtain ⟨b,hb⟩ := hu
  have hi := hasFDerivAt_ringInverse (𝕜 := ℝ) b
  rw [hb] at hi
  rw [← hb,Ring.inverse_unit]
  exact hi.comp_hasDerivAt 0 h


variable (p v : Triple) (s σ : ℝ)

def shift (a b : Operator) (t : ℝ) := a + t • b

theorem shift_deriv (a b : Operator) : HasDerivAt (shift a b) b 0 := by
  unfold shift
  simpa using (((hasDerivAt_id' (0:ℝ)).smul_const b).const_add a)

def path (t : ℝ) : Triple :=
  (shift p.1 v.1 t, shift p.2.1 v.2.1 t, shift p.2.2 v.2.2 t)

theorem at_zero : path p v 0 = p := by simp [path,shift]

theorem path_deriv : HasDerivAt (path p v) v 0 :=
  (shift_deriv _ _).prodMk ((shift_deriv _ _).prodMk (shift_deriv _ _))

/-- The first principal component is a derivative on the graph of the free operator. -/
def hit := (v.1 + v.2.2 * free.G) * Ring.inverse (terminalFactor s p)

private theorem inner_line (h : IsUnit (terminalFactor s p)) :
    HasDerivAt (fun t => terminalGreen s (path p v t)) (-(terminalGreen s p * hit p v s)) 0 := by
  have he : HasDerivAt (fun t => terminalFactor s (path p v t)) (v.1 + v.2.2 * free.G) 0 :=
    (shift_deriv p.1 v.1).add (((shift_deriv p.2.2 v.2.2).add_const
      (Screen.iso.L s)).mul_const free.G)
  have hi := (inverse_at (by rw [at_zero]; exact h) he).const_mul free.G
  rw [at_zero,mul_neg] at hi
  simpa only [terminalGreen,hit,mul_assoc] using hi

private theorem middle_line (h : IsUnit (terminalFactor s p)) :
    HasDerivAt (fun t => terminalV s (path p v t))
      (Screen.iso.F s * (terminalGreen s p * hit p v s) * Screen.iso.F s) 0 := by
  have hi := ((((inner_line p v s h).sub_const (Screen.iso.shortGreen s)).const_mul
    (Screen.iso.F s)).mul_const (Screen.iso.F s)).neg
  rw [mul_neg,neg_mul,neg_neg] at hi
  exact hi

private theorem inverse_model (A X Y Z D : Operator) (f : ℝ → Operator)
    (hk : IsUnit A) (he : f 0 = A) (h : HasDerivAt f (X * (Y * Z) * X * D) 0) :
    HasDerivAt (fun t => D * Ring.inverse (f t))
      (-((D * Ring.inverse A) * X * Y * Z * X * (D * Ring.inverse A))) 0 := by
  have hi := (inverse_at (he.symm ▸ hk) h).const_mul D
  rw [he] at hi
  simpa only [mul_neg,mul_assoc] using hi

private theorem factor_line (h : IsUnit (terminalFactor s p)) :
    HasDerivAt (fun t => terminalDamp s σ (path p v t))
      (Screen.iso.F s * (terminalGreen s p * hit p v s) * Screen.iso.F s * free.G) 0 :=
  (((middle_line p v s h).mul_const free.G).const_add (principal free)).sub_const
    ((Complex.I*(σ:ℂ)) • free.G)

private theorem outer_line (h : IsUnit (terminalFactor s p))
    (hk : IsUnit (terminalDamp s σ p)) :
    HasDerivAt (fun t => terminal s σ (path p v t))
      (-(terminal s σ p * Screen.iso.F s * terminalGreen s p * hit p v s *
        Screen.iso.F s * terminal s σ p)) 0 := by
  have hi := inverse_model (terminalDamp s σ p) (Screen.iso.F s) (terminalGreen s p)
    (hit p v s) free.G (fun t => terminalDamp s σ (path p v t)) hk
    (congrArg (terminalDamp s σ) (at_zero p v)) (factor_line p v s σ h)
  unfold terminal
  exact hi

theorem derivative (h : IsUnit (terminalFactor s p)) (hk : IsUnit (terminalDamp s σ p))
    (hd : DifferentiableAt ℝ (terminal s σ) p) :
    fderiv ℝ (terminal s σ) p v =
      -(terminal s σ p * Screen.iso.F s * terminalGreen s p * hit p v s *
        Screen.iso.F s * terminal s σ p) := by
  have hu : HasFDerivAt (terminal s σ) (fderiv ℝ (terminal s σ) p) (path p v 0) := by
    rw [at_zero]
    exact hd.hasFDerivAt
  have hr : HasDerivAt (terminal s σ ∘ path p v) (fderiv ℝ (terminal s σ) p v) 0 :=
    hu.comp_hasDerivAt 0 (path_deriv p v)
  exact hr.unique (outer_line p v s σ h hk)

end Pin
end Critical.Shield.Method.Vary.Lens
