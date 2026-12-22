import Critical.ShortExpansion
import Critical.ThirdCenter
import Critical.TensorBase
import FixedMass.ScreeningMultiplication

/-!
# Measurable short observations and their good-event expansion, §13

U is the bounded perturbation before rescaling, G the screened inverse
at the test scale, and S the screened inverse at the observation scale.
Only the action of U on deterministic vectors is assumed measurable.
The two contractions in the moment estimate use the actual linear and
quadratic expressions in this same potential.
-/

noncomputable section
namespace Critical.ShortTest
open FixedMass PAM4D MeasureTheory
open scoped InnerProductSpace FixedMass

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

structure Random (Ω : Type*) [MeasurableSpace Ω] where
  K : UnitTorusOperator
  P : UnitTorusOperator
  K' : UnitTorusOperator
  f : UnitTorusL2
  ψ : UnitTorusL2
  w : ℝ
  U : Ω → UnitTorusOperator
  G : Ω → UnitTorusOperator
  S : Ω → UnitTorusOperator
  mu : ∀ u, Measurable (fun ω => U ω u)
  mg : Measurable G
  ms : Measurable S

namespace Random
variable {Ω : Type*} [MeasurableSpace Ω]

/-- On a recorded sample, the perturbation is already measurable on
vectors. No common bound on its norm is required. -/
def ofSample (a : Modes.Sample Ω) (K P K' : UnitTorusOperator)
    (f ψ : UnitTorusL2) (w : ℝ) (G S : Ω → UnitTorusOperator)
    (mg : Measurable G) (ms : Measurable S) : Random Ω :=
  ⟨K,P,K',f,ψ,w,a.V,G,S,a.meas,mg,ms⟩

variable (d : Random Ω)

def V (ω : Ω) : UnitTorusOperator :=
  ((d.w^2 : ℝ) : ℂ) • (-d.U ω + d.U ω * d.G ω * d.U ω)

def R (ω : Ω) : UnitTorusOperator :=
  (((d.w^2)⁻¹ : ℝ) : ℂ) • d.S ω

def X (ω : Ω) : ℝ := (⟪d.ψ,d.V ω d.ψ⟫_ℂ).re

def Q (ω : Ω) : ℝ :=
  (⟪d.V ω d.ψ,(d.K*d.P + d.P*d.K'*d.P) (d.V ω d.ψ)⟫_ℂ).re

def Z (ω : Ω) : ℝ := (⟪d.f,d.R ω d.f⟫_ℂ).re

def c : ℝ := (⟪d.f,d.ψ⟫_ℂ).re

theorem measurableV (u : UnitTorusL2) : Measurable (fun ω => d.V ω u) := by
  letI : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
  have hg := measurable_operator_apply_random d.G (fun x => d.mg.apply_continuousLinearMap x)
    (d.mu u)
  have hu := measurable_operator_apply_random d.U d.mu hg
  have hs : Continuous (fun x : UnitTorusL2 => ((d.w^2 : ℝ) : ℂ) • x) :=
    continuous_const.smul continuous_id
  exact hs.measurable.comp ((d.mu u).neg.add hu)

theorem measurableR (u : UnitTorusL2) : Measurable (fun ω => d.R ω u) := by
  have hs : Continuous (fun x : UnitTorusL2 => (((d.w^2)⁻¹ : ℝ) : ℂ) • x) :=
    continuous_const.smul continuous_id
  exact hs.measurable.comp (d.ms.apply_continuousLinearMap u)

theorem measurableX : Measurable d.X := by
  have h : Continuous (fun v : UnitTorusL2 => (⟪d.ψ,v⟫_ℂ).re) :=
    Complex.continuous_re.comp (continuous_const.inner continuous_id)
  exact h.measurable.comp (d.measurableV d.ψ)

theorem measurableQ : Measurable d.Q := by
  let A := d.K*d.P + d.P*d.K'*d.P
  have h : Continuous (fun v : UnitTorusL2 => (⟪v,A v⟫_ℂ).re) :=
    Complex.continuous_re.comp (continuous_id.inner A.continuous)
  exact h.measurable.comp (d.measurableV d.ψ)

theorem measurableZ : Measurable d.Z := by
  have h : Continuous (fun v : UnitTorusL2 => (⟪d.f,v⟫_ℂ).re) :=
    Complex.continuous_re.comp (continuous_const.inner continuous_id)
  exact h.measurable.comp (d.measurableR d.f)

theorem scaled (ω : Ω) : d.Z ω = (⟪d.f,d.S ω d.f⟫_ℂ).re / d.w^2 := by
  rw [Z,R,ContinuousLinearMap.smul_apply,inner_smul_right,Complex.re_ofReal_mul,
    inv_mul_eq_div]

theorem eval_eq (p : Translates) (hf : d.f = p.f 0) (hw : d.w = p.w) (ω : Ω) :
    d.Z ω = p.eval (d.S ω) 0 := by
  rw [d.scaled,Translates.eval,hf,hw]

theorem test_eq {I : Type*} [TopologicalSpace I] {w C : ℝ} (a : Family I w C) (p : I)
    (hf : d.f = a.f p) (hw : d.w = w) (ω : Ω) :
    d.Z ω = (a.test p).val (kernel16 (d.S ω)) := by
  rw [d.scaled,a.apply,hf,hw]

/-- The localized operator norm, the loss from truncation, and the
effect of the defect in the equation for the lifted vector. -/
def error (ω : Ω) (e : UnitTorusL2) (T : UnitTorusOperator) (z : UnitTorusL2) : ℝ :=
  ‖T.adjoint * (d.R ω-d.K') * T‖ * ‖z‖^2 +
  ‖d.R ω-d.K'‖ * (‖d.P (d.V ω d.ψ)‖ + ‖T z‖) * ‖d.P (d.V ω d.ψ) - T z‖ +
  ‖d.f + d.P (d.V ω d.ψ)‖ * (‖d.R ω‖ * ‖e‖)

theorem deviation (ω : Ω) {h e : UnitTorusL2}
    (a : Expansion d.K d.P (d.R ω) (d.V ω) d.K' d.f d.ψ h e)
    (T : UnitTorusOperator) (z : UnitTorusL2) :
    |d.Z ω - (d.c + d.X ω + d.Q ω)| ≤ d.error ω e T z :=
  a.localized T z

open Third in
/-- The local expansion need only hold off the exceptional event. None
of the witness vectors or cutoff operators require measurable choices. -/
structure Budget (μ : Measure Ω) (E : Set Ω) (g b N C b₀ : ℝ) : Prop where
  measurableE : MeasurableSet E
  positive : 0 < g
  rate : g^2 ≤ C/N
  leading : b₀/N ≤ b
  envelope : ∃ M : Ω → ℝ, Measurable M ∧ Integrable (fun ω => M ω^5) μ ∧
    (∫ ω, M ω^5 ∂μ) ≤ C*N^(1/100:ℝ) ∧
    ∀ᵐ ω ∂μ, 0 ≤ M ω ∧ |d.X ω| ≤ g*M ω ∧ |d.Q ω| ≤ g^2*M ω ∧
      (ω ∉ E → ∃ (h e : UnitTorusL2) (T : UnitTorusOperator) (z : UnitTorusL2),
        Expansion d.K d.P (d.R ω) (d.V ω) d.K' d.f d.ψ h e ∧
        d.error ω e T z ≤ N^(-1/50:ℝ)*g^2*M ω)
  signal : Signal (∫ ω, Third.center μ d.X ω^3 ∂μ)
    (∫ ω, Third.center μ d.X ω^2*Third.center μ d.Q ω ∂μ) b (coefficient*b₀^2/16) N⁻¹

variable {μ : Measure Ω} {E : Set Ω} {g b N C b₀ : ℝ}

theorem raw (h : d.Budget μ E g b N C b₀) :
    Third.Raw μ d.X d.Q d.Z E d.c g b N C b₀ := by
  obtain ⟨M,hm,hi,hu,ht⟩ := h.envelope
  refine ⟨d.measurableX,d.measurableQ,d.measurableZ,h.measurableE,h.positive,h.rate,h.leading,
    ⟨M,hm,hi,hu,?_⟩,h.signal⟩
  filter_upwards [ht] with ω hw
  refine ⟨hw.1,hw.2.1,hw.2.2.1,fun hω => ?_⟩
  obtain ⟨_,_,T,z,a,hb⟩ := hw.2.2.2 hω
  exact (d.deviation ω a T z).trans hb

end Random
end Critical.ShortTest

