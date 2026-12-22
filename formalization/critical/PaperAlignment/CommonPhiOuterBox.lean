import PaperAlignment.CommonPrescribedWindow
import PaperAlignment.CommonPrescribedDirection

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace ContDiff
local instance commonPhiOuterBoxFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}


open Method Alarm
open Tangent.Match Lifts
namespace FrozenMatrix
variable {Q : ℝ} {M' : KineticMatrix}

/-- The parameter Q is the variance q, so the bare amplitude is its square root. -/
def cutoff (hL : 0 < L) (hQ : 0 < Q) : Cutoff :=
  ⟨Real.exp (-L),Real.sqrt Q * Real.sqrt L,Real.exp_pos _,
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hL),by positivity⟩

@[simp] theorem length_eq (hL : 0 < L) (hQ : 0 < Q) :
    (cutoff hL hQ).length = L := by
  simp only [Cutoff.length,logCutoff,cutoff,one_div,Real.log_inv,Real.log_exp,neg_neg]

@[simp] theorem coupling_eq (hL : 0 < L) (hQ : 0 < Q) :
    coupling (cutoff hL hQ).strength (cutoff hL hQ).ε = Real.sqrt Q := by
  change Real.sqrt Q * Real.sqrt L / Real.sqrt (cutoff hL hQ).length = _
  rw [length_eq,mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hL).ne']

theorem clock_eq (hL : 0 < L) (hQ : 0 < Q) (Gₐ : KineticMatrix) :
    (cutoff hL hQ).y*Real.sqrt Gₐ.det/(cutoff hL hQ).length - 1 =
      (coefficient Gₐ * L * Q)⁻¹ - 1 := by
  rw [Cutoff.reciprocal,coupling_eq,length_eq,inv_pow,Real.sq_sqrt hQ.le,
    coefficient,div_eq_mul_inv,div_eq_mul_inv]
  simp only [TwoLoop.Return.d₀,mul_inv,inv_inv]
  ring_nf
  rw [inv_inv]
  ring

theorem mass_unit (hL : 0 < L) (hQ : 0 < Q) (C : ℝ) :
    C*(coupling (cutoff hL hQ).strength (cutoff hL hQ).ε)^2*((cutoff hL hQ).ε⁻¹)^2 =
      C*Q*Real.exp (2*L) := by
  rw [coupling_eq,Real.sq_sqrt hQ.le,inv_pow,←one_div,Seed.inv_sq,length_eq]

theorem anchor_cube {n : ℕ} (hn : 2 ≤ n) {G Gₐ : KineticMatrix}
    (hG : matrixCube Gₐ (1/128))
    (hnear : ∀ l k, |G l k - Gₐ l k| ≤ ((n:ℝ)^4)⁻¹) :
    matrixCube G (1/8) := by
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have he := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2^4)
    (pow_le_pow_left₀ (by norm_num) hn' 4)
  rw [one_div] at he
  intro l k
  refine (abs_sub_le (G l k) (Gₐ l k) _).trans ((add_le_add (hnear l k) (hG l k)).trans ?_)
  rw [one_div] at he
  linarith only [he]


end FrozenMatrix
end Critical.Shield.Prescribed
