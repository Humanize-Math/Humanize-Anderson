import Critical.TransitTangentResolve

noncomputable section
namespace Critical.Shield.Method.Vary.Lens
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open Trajectory.FirstContact RealAxis.HeatSymbol
open scoped FixedMass NNReal InnerProductSpace
local instance transitTangentPotentialInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 840000
set_option maxRecDepth 4096


variable {Y : Type} [MeasurableSpace Y] {β σ : ℝ} (d : Contact Y β) (z : Y)

private theorem inverse_at {p : ℝ → Operator} {D : Operator}
    (hu : IsUnit (p 0)) (h : HasDerivAt p D 0) :
    HasDerivAt (fun t => Ring.inverse (p t))
      (-(Ring.inverse (p 0) * D * Ring.inverse (p 0))) 0 := by
  obtain ⟨b,hb⟩ := hu
  have hi := hasFDerivAt_ringInverse (𝕜 := ℝ) b
  rw [hb] at hi
  rw [← hb,Ring.inverse_unit]
  exact hi.comp_hasDerivAt 0 h

private theorem product (V G D P : Operator) :
    -(P*(-D + ((D*G + V*(-(G*D*G)))*V + (V*G)*D))*P) =
      P*(1-V*G)*D*(1-G*V)*P := by
  simp only [mul_add,add_mul,mul_sub,sub_mul,one_mul,mul_one,mul_assoc,mul_neg,neg_mul]
  abel

variable (p : Triple) (D : Operator)
private def line (t : ℝ) : Triple := (p.1,p.2.1,p.2.2+t • D)

private theorem base : line p D 0 = p := by simp [line]

private theorem direction : HasDerivAt (line p D) (0,0,D) 0 := by
  have h : HasDerivAt (fun t : ℝ => p.2.2 + t • D) D 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const D).const_add p.2.2)
  exact (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk h)

private theorem short_line (h : IsUnit (screenedFactor p)) :
    HasDerivAt (fun t => short (line p D t)) (-(short p*D*short p)) 0 := by
  have hp : HasDerivAt (fun t => (line p D t).2.2) D 0 := by
    change HasDerivAt (fun t : ℝ => p.2.2 + t • D) D 0
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const D).const_add p.2.2)
  have he : HasDerivAt (fun t => screenedFactor (line p D t)) (D*free.G) 0 :=
    (hp.mul_const free.G).const_add (Ring.inverse (zeroHeat p)*p.1)
  have hi := (inverse_at (by rw [base]; exact h) he).const_mul free.G
  rw [base,mul_neg] at hi
  simpa only [short,mul_assoc] using hi

private theorem effective_line (h : IsUnit (screenedFactor p)) :
    HasDerivAt (fun t => effectiveV (line p D t))
      (p.2.1 * (1-p.2.2*short p) * D * (1-short p*p.2.2) * p.2.1) 0 := by
  have hp : HasDerivAt (fun t => (line p D t).2.2) D 0 := by
    change HasDerivAt (fun t : ℝ => p.2.2 + t • D) D 0
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const D).const_add p.2.2)
  have hh := ((((hp.neg.add ((hp.mul (short_line p D h)).mul hp)).const_mul p.2.1).mul_const
    p.2.1).neg)
  rw [base] at hh
  rw [← product p.2.2 (short p) D p.2.1]
  exact hh

private theorem response_line (h : IsUnit (screenedFactor p))
    (hk : IsUnit (dampFactor σ p)) :
    HasDerivAt (fun t => response σ (line p D t))
      (-(response σ p * p.2.1 * (1-p.2.2*short p) * D *
        (1-short p*p.2.2) * p.2.1 * response σ p)) 0 := by
  have hf := (((effective_line p D h).mul_const free.G).const_add p.1).sub_const
    ((Complex.I*(σ:ℂ)) • free.G)
  change HasDerivAt (fun t => dampFactor σ (line p D t)) _ 0 at hf
  have hi := (inverse_at (by rw [base]; exact hk) hf).const_mul free.G
  rw [base,mul_neg] at hi
  have he {F A B C D E : Operator} : -(F*(A*(B*C*D*E*B*F)*A)) =
      -(F*A*B*C*D*E*B*(F*A)) := by simp only [mul_assoc]
  rw [he] at hi
  exact hi

private theorem derivative (h : IsUnit (screenedFactor p))
    (hk : IsUnit (dampFactor σ p)) (hd : DifferentiableAt ℝ (response σ) p) :
    fderiv ℝ (response σ) p (0,0,D) =
      -(response σ p * p.2.1 * (1-p.2.2*short p) * D *
        (1-short p*p.2.2) * p.2.1 * response σ p) := by
  have hu : HasFDerivAt (response σ) (fderiv ℝ (response σ) p) (line p D 0) := by
    rw [base]
    exact hd.hasFDerivAt
  have hr : HasDerivAt ((response σ) ∘ line p D) (fderiv ℝ (response σ) p (0,0,D)) 0 :=
    hu.comp_hasDerivAt 0 (direction p D)
  exact hr.unique (response_line p D h hk)

set_option maxHeartbeats 270000 in
theorem potential_jet (hσ : 0 < σ) :
    fderiv ℝ (response σ) (triple d z) (0,0,D) =
      -(d.d.atDamping σ z * d.P * (1-d.b.V z*d.G z) * D *
        (1-d.G z*d.b.V z) * d.P * d.d.atDamping σ z) := by
  have he := derivative (triple d z) D (short_spec d z).1 (damp_spec d z hσ).1
    ((response_smooth d z hσ).differentiableAt le_rfl)
  rw [← (damp_spec d z hσ).2,← (short_spec d z).2] at he
  simpa only [triple] using he

end Critical.Shield.Method.Vary.Lens
