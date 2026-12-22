import PaperAlignment.CommonPhiDynamic
import PaperAlignment.CommonPhiFinite

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiRealityFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}

local notation "Input" => ℝ × State × State
open Method
local notation "P₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Q₀" => (Method.supply P)

open Tangent VaryMatrix
open scoped ContinuousMap
open Alarm Selection
open scoped ComplexConjugate
namespace PhiPlane
variable {hₐ : matrixCube Gₐ (1/8)} {w : Input} {j : ℕ} (h : PhiPlane a hₐ w)
  (hj : j < a.grid.k) (z : Space Ω)
local notation "τ" => a.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "α₀" => matrixHeat Gₐ hₐ

private theorem conjugate (f : UnitTorusL2) (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr (unitTorusL2Conjugation f) k =
      conj ((torusOperatorFourierBasis 1).repr f (-k)) := by
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply,
    torusOperatorFourierBasis_apply,← inner_unitTorusL2Conjugation,
    unitTorusL2Conjugation_mode,neg_neg]

private theorem even_symbol (G : KineticMatrix) (k : Grid 4) :
    matrixSymbol G (-k) = matrixSymbol G k := by
  simp only [matrixSymbol,matrixForm,periodicFrequency,gridPoint,Pi.neg_apply,Int.cast_neg,
    mul_neg,neg_mul,neg_neg]

theorem smoother_real {t N : ℝ} (hₐ : matrixCube Gₐ (1/8)) (ht : 0 < t) (hn : 0 < N) :
    PreservesReal (Phi.operator hₐ ht hn) := by
  have hc (k : Grid 4) : conj (Phi.coefficient hₐ ht hn (-k)) = Phi.coefficient hₐ ht hn k := by
    rw [Phi.coefficient,Phi.coefficient,←integral_conj]
    apply integral_congr_ae
    filter_upwards with x
    simp only [Phi.mode,torusOperatorModeFn,inv_one,one_pow,Complex.ofReal_one,one_mul,
      Pi.neg_apply,fourier_neg,map_prod,map_mul,Complex.conj_ofReal,starRingEnd_self_apply]
  intro f
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [conjugate,Phi.operator,torusFourierMultiplier_repr,torusFourierMultiplier_repr,conjugate,
    map_mul,hc]

theorem multiplier_real (f : C(UnitTorus,ℝ)) : PreservesReal (Screen.multiplication f) := by
  intro u
  let g : C(UnitTorus,ℂ) := ⟨fun x => (f x:ℂ),Complex.continuous_ofReal.comp f.continuous⟩
  apply Lp.ext
  filter_upwards [unitTorusL2Conjugation_coe (torusMultiplication g u),torusMultiplication_coe g u,
    torusMultiplication_coe g (unitTorusL2Conjugation u),unitTorusL2Conjugation_coe u]
    with x h₁ h₂ h₃ h₄
  change unitTorusL2Conjugation (torusMultiplication g u) x =
    torusMultiplication g (unitTorusL2Conjugation u) x
  rw [h₁,h₂,h₃,h₄,map_mul]
  simp [g]

theorem phase_real (k : ℕ) : PreservesReal (h.phase k z) := by
  induction k with
  | zero =>
    exact PreservesReal.clip B h.allowed.data.i.strength h.allowed.data.i.ε (h.allowed.data.c-1)
      (Resampling.field φ (Seed.copy W 0) h.allowed.data.i z)
  | succ k ih =>
    unfold phase stage
    rw [(h.allowed.phi_formula hₐ z k).2]
    exact ih.add ((smoother_real _ _ _).correction (multiplier_real _) _ _)

theorem reflects (k : ℕ) {t : ℝ} (ht : 0 < t) :
    Reflects (Local.op (α₀) (h.layer k z) t) := by
  obtain ⟨hG,hk⟩ := h.allowed.phiSymbol hₐ k
  let d := matrixKinetic (G w.2.1) hG
  have hh (u) : unitTorusL2Conjugation (d.G u) = d.G (unitTorusL2Conjugation u) := by
    apply (torusOperatorFourierBasis 1).repr.injective
    ext j
    unfold d matrixKinetic
    rw [conjugate,symbolGreen_repr,symbolGreen_repr,conjugate,even_symbol,map_mul,
      map_inv₀,Complex.conj_ofReal]
  have hc (u) : Screen.corr (α₀) t (unitTorusL2Conjugation u) =
      unitTorusL2Conjugation (Screen.corr (α₀) t u) := by
    apply (torusOperatorFourierBasis 1).repr.injective
    ext j
    rw [Screen.corr_repr _ ht,conjugate,conjugate,Screen.corr_repr _ ht,
      map_mul,Complex.conj_ofReal]
    simp only [matrixHeat,even_symbol]
  intro u
  have hr : PreservesReal ((h.stage k).V z) := h.phase_real z k
  unfold layer
  rw [Local.op_apply,Local.op_apply,Sample.apply,Sample.apply,map_add,map_add,hr,
    show (h.stage k).ref.D = d.D from hk]
  change d.D (unitTorusDomainConjugation u) + (h.stage k).V z (unitTorusL2Conjugation u) +
    Screen.corr (α₀) t (unitTorusL2Conjugation u) = _
  rw [hc]
  congr 2
  have he : unitTorusDomainConjugation u =
      ⟨d.G (unitTorusL2Conjugation (d.D u)),d.inv.inDomain _⟩ := by
    apply Subtype.ext
    change unitTorusL2Conjugation u = d.G (unitTorusL2Conjugation (d.D u))
    rw [← hh,d.inv.inverse_apply]
  rw [he]
  exact d.inv.apply_inverse _

end PhiPlane
end Critical.Shield.Prescribed
