import Critical.MeterBasis
import Critical.MeterInverse

/-! The kinetic part is affine, so the two-sided directional
difference at any admissible pair is an exact Fourier multiplier. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

private def rateMultiplier (v : State) (k : Grid 4) : ℂ :=
  ↑((matrixSymbol (G v) k - matrixSymbol 1 k)/massiveFrequency 1 k)

private theorem rate_bound (v : State) (k) :
    ‖rateMultiplier v k‖ ≤ 4*‖kinetic v‖ := by
  have hf := massiveFrequency_pos zero_lt_one k
  rw [rateMultiplier,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos hf,div_le_iff₀ hf]
  exact (matrixSymbol_change (norm_nonneg _) (cube v le_rfl) k).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity))

def kineticJet (v : State) : Hamiltonian :=
  (torusFourierMultiplier (L := 1) _
    (by positivity : 0 ≤ 4*‖kinetic v‖) (rate_bound v)).toLinearMap.comp (bareDomainOperator 1)

theorem kineticJet_repr (v : State) (f : UnitTorusDomain) (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr (kineticJet v f) k =
      ((matrixSymbol (G v) k - matrixSymbol 1 k : ℝ):ℂ) *
        (torusOperatorFourierBasis 1).repr (f:UnitTorusL2) k := by
  rw [kineticJet,LinearMap.comp_apply,ContinuousLinearMap.coe_coe,torusFourierMultiplier_repr,
    bareDomainOperator_repr,rateMultiplier,← mul_assoc,← Complex.ofReal_mul,
    div_mul_cancel₀ _ (massiveFrequency_pos zero_lt_one k).ne']

theorem kineticJet_bound (v : State) (f : UnitTorusDomain) :
    ‖kineticJet v f‖ ≤ 4*‖kinetic v‖ * ‖torusFreeGenerator 1 f‖ := by
  rw [kineticJet,LinearMap.comp_apply,ContinuousLinearMap.coe_coe,
    show bareDomainOperator 1 = torusFreeGenerator 1 by simp [bareDomainOperator]]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
    (torusFourierMultiplier_norm_le _ _ (rate_bound v)) (norm_nonneg _))

private theorem symbol_eq (x v : State) (θ : ℝ) (k : Grid 4) :
    matrixSymbol (G (x+θ • v)) k - matrixSymbol (G x) k =
      θ*(matrixSymbol (G v) k - matrixSymbol 1 k) := by
  simp only [matrixSymbol,add_sub_add_left_eq_sub,matrixForm,← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [G,Matrix.of_apply,Prod.snd_add,Prod.smul_snd,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem kineticJet_eq {v : Input} {θ : ℝ} (h : s.Room w) (g : s.Room (w+θ • v))
    (j : ℕ) (f : UnitTorusDomain) :
    (g.stage j).ref.D f - (h.stage j).ref.D f = (θ:ℂ) • kineticJet v.2.1 f := by
  rw [g.kinetic_stage,h.kinetic_stage]
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [map_sub,map_smul,lp.coeFn_sub,Pi.sub_apply,lp.coeFn_smul,Pi.smul_apply,
    matrixKinetic_repr,matrixKinetic_repr,kineticJet_repr,← sub_mul,smul_eq_mul,
    ← mul_assoc,← Complex.ofReal_sub,← Complex.ofReal_mul]
  congr 2
  rw [Gauge.Room.data,Gauge.Room.data,(values _ _ g.inside).2.2,(values _ _ h.inside).2.2]
  exact symbol_eq w.2.1 v.2.1 θ k

end Critical.Shield.Method.Vary
