import PaperAlignment.ShapeChordPolyOperator

/-! The derivative of the cubic polynomial is the difference of the two
physical signed insertions and one scalar insertion. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Residual.Touch
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 420000
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
open Born Shield.Alarm ProbabilityTheory
open Critical.Shield.Method.Vary.Gauge.Shot
local instance chordPolyDiffOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
open Shield.Alarm.Mass
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (ρ φ ψ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) {δ : ℝ} (y : Contact Ω δ)
  (g c a : ℝ)
local notation "μ" => (P : Measure Ω)
local notation "k₀" => y.a.shortGreen y.s
local notation "e₀" => unitVector
local notation "d₀" => freeNoise ρ W i g
local notation "d₁" => freeNoise φ W i g
local notation "d₂" => freeNoise ψ W i g

def shapeTrial (z : Ω) :=
  target ρ W i y ψ g c (e₀) (e₀) z - target ρ W i y φ g c (e₀) (e₀) z -
    (a:ℂ)*massTrial ρ W i y g z

def shapeFull (z : Ω) :=
  core W i y ψ g (e₀) (e₀) z - core W i y φ g (e₀) (e₀) z - (a:ℂ)*massFull y z

theorem shape_gap (z : Ω) :
    shapeFull φ ψ W i y g a z - shapeTrial ρ φ ψ W i y g c a z =
      pricePair ρ W i y ψ g c (e₀) (e₀) z - pricePair ρ W i y φ g c (e₀) (e₀) z -
        (a:ℂ)*massPair ρ W i y g (e₀) (e₀) z := by
  rw [← mass_pair]
  unfold shapeFull shapeTrial pricePair
  ring

theorem shape_step (z : Ω) :
    diagonal (polynomialStep (k₀) ((d₀) z) ((d₀) z) (massDrift c) (massDrift c)
      ((d₂) z-(d₁) z) (massDot y.S a)) = shapeTrial ρ φ ψ W i y g c a z := by
  have hk : RealAdjoint (k₀) := y.a.sym_short _
  have he : RealAdjoint ((d₂) z-(d₁) z) := by
    intro f h
    simp only [ContinuousLinearMap.sub_apply,inner_sub_left,inner_sub_right,
      symmNoise ψ W i g z f h,symmNoise φ W i g z f h]
  rw [diagonal,sandwich hk (symmNoise ρ W i g z) (symmMass c) he,massDot,mass_entry,
    shapeTrial]
  congr 1
  · have hh := trial_linear (k₀) ((d₀) z) (massDrift c) ((d₀) z) ((d₂) z) ((d₁) z)
      0 1 1 (e₀)
    simp only [Complex.ofReal_one,Complex.ofReal_zero,one_smul,zero_smul,zero_add,zero_mul,one_mul] at hh
    exact hh
  · rw [massTrial,Complex.ofReal_div,div_eq_mul_inv,mul_assoc]
    rfl

def shapePolynomial (t : ℝ) (z : Ω) :=
  motion (k₀) ((d₀) z) (massDrift c) ((d₂) z-(d₁) z) (massDot y.S a) t

theorem shape_deriv (z : Ω) (t : ℝ) :
    HasDerivAt (fun s => shapePolynomial ρ φ ψ W i y g c a (s-t) z)
      (shapeTrial ρ φ ψ W i y g c a z) t := by
  have hd := motion_deriv (k₀) ((d₀) z) (massDrift c) ((d₂) z-(d₁) z) (massDot y.S a)
  rw [shape_step] at hd
  have hd' := (hasDerivAt_id' t).sub_const t
  have hd'' : HasDerivAt (motion (k₀) ((d₀) z) (massDrift c) ((d₂) z-(d₁) z) (massDot y.S a))
      (shapeTrial ρ φ ψ W i y g c a z) (t-t) := by rw [sub_self]; exact hd
  simpa only [shapePolynomial,Function.comp_def,one_smul] using hd''.scomp t (h := fun s => s-t) hd'

end Critical.Trajectory.FirstContact.Outer.Residual.Touch
end