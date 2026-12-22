import Critical.OriginTerms
import Critical.LoopInitialSeries

/-! Differentiation of the Wick polynomial at fixed smoothing time.
The logarithmic cutoff, scaled mass and bare variance move together. -/
noncomputable section
namespace Critical.Tangent.Origin
open Filter Topology
set_option maxHeartbeats 370000

variable {N A L θ g t C H J ℓ M d w a : ℝ}

open PAM4D FixedMass Modes TwoLoop TwoLoop.Return
variable {φ : UnitTorusMollifier} {Q G : KineticMatrix} {ε c : ℝ}


def zeroWeight (τ : ℝ) := (1-Real.exp (-τ))/τ

theorem zero_bound {τ : ℝ} (h : 0 < τ) : |zeroWeight τ| ≤ 1 := by
  have hh := Real.exp_le_one_iff.mpr (neg_nonpos.mpr h.le)
  rw [zeroWeight,abs_of_nonneg (div_nonneg (sub_nonneg.mpr hh) h.le),div_le_one h]
  linarith only [Real.add_one_le_exp (-τ)]

def contractions (φ : UnitTorusMollifier) (Q : KineticMatrix) (ε ℓ c : ℝ) : Terms :=
  let τ := (ε*ℓ)^2
  ⟨τ*sumI φ ε τ Q,τ*jetI φ ε τ Q,sumZ φ ε τ Q,jetSum φ ε τ Q,τ*(c-1),zeroWeight τ⟩

def meanCurve (φ : UnitTorusMollifier) (Q : KineticMatrix) (ε ℓ c g a w h : ℝ) :=
  let τ := (ε*ℓ)^2
  (g^2+h*w)*(τ*sumI φ (ε*Real.exp (-h)) τ Q) - (τ*(c-1)+h*a)

def varianceCurve (φ : UnitTorusMollifier) (Q : KineticMatrix) (ε ℓ c g a w h : ℝ) :=
  let τ := (ε*ℓ)^2
  let q := g^2+h*w
  q + q^2*sumZ φ (ε*Real.exp (-h)) τ Q +
    4*zeroWeight τ*(q*meanCurve φ Q ε ℓ c g a w h)

theorem mean_zero : meanCurve φ Q ε ℓ c g a w 0 = (contractions φ Q ε ℓ c).linear g := by
  simp only [meanCurve,neg_zero,Real.exp_zero,mul_one,zero_mul,add_zero,Terms.linear,contractions]

variable (h : InitialSeries φ ε ℓ Q d H)
include h

theorem mean_derivative :
    HasDerivAt (meanCurve φ Q ε ℓ c g a w) ((contractions φ Q ε ℓ c).drift g a w) 0 := by
  have hq := ((hasDerivAt_id' (0:ℝ)).mul_const w).const_add (g^2)
  have hc := ((hasDerivAt_id' (0:ℝ)).mul_const a).const_add ((ε*ℓ)^2*(c-1))
  have hd := (hq.mul (h.massDeriv.const_mul ((ε*ℓ)^2))).sub hc
  simpa only [meanCurve,Terms.drift,contractions,neg_zero,Real.exp_zero,mul_one,
    one_mul,zero_mul,add_zero] using hd

theorem variance_derivative :
    HasDerivAt (varianceCurve φ Q ε ℓ c g a w) ((contractions φ Q ε ℓ c).variance g a w) 0 := by
  have hq := ((hasDerivAt_id' (0:ℝ)).mul_const w).const_add (g^2)
  have hd := (hq.add ((hq.pow 2).mul h.varianceDeriv)).add
    ((hq.mul (mean_derivative (c := c) (a := a) (g := g) (w := w) h)).const_mul
      (4*zeroWeight ((ε*ℓ)^2)))
  simp only [mean_zero,neg_zero,Real.exp_zero,mul_one,one_mul,zero_mul,add_zero] at hd
  convert hd using 1
  simp only [Terms.variance,contractions]
  ring

end Critical.Tangent.Origin
