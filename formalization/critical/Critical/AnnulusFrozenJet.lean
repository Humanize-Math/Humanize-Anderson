import Critical.AnnulusFrozenEnergy
import Critical.MeterAffine

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularFrozenJetInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 170000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

namespace Gauge.Room
variable (h : s.Room w)
open RealAxis.HeatSymbol

local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small

open VaryMatrix
variable {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}
variable (hj : j < s.grid.k) (z : ℕ → Ω)
local notation "τ" => s.grid.t (j+1)


private theorem jet_symbol (x y : State) (c : ℝ) (k : Grid 4) :
    matrixSymbol (G (c • (x-y))) k - matrixSymbol 1 k =
      c*(matrixSymbol (G x) k - matrixSymbol (G y) k) := by
  simp only [matrixSymbol,add_sub_add_left_eq_sub,matrixForm,← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  simp only [G,Matrix.of_apply,Prod.snd_sub,Prod.smul_snd,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

private theorem jet_sub (x y : State) (f : UnitTorusDomain) :
    kineticJet x f - kineticJet y f = kineticJet (x-y) f := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  have hh := jet_symbol x y 1 k
  rw [one_smul,one_mul] at hh
  rw [map_sub,lp.coeFn_sub,Pi.sub_apply,kineticJet_repr,kineticJet_repr,kineticJet_repr,
    hh,←sub_mul,←Complex.ofReal_sub,sub_sub_sub_cancel_right]

private theorem jet_secant (g : s.Room u) (f : UnitTorusDomain) (c : ℝ) :
    kineticJet (c • (w-u)).2.1 f =
      c • ((h.frozenStage j).ref.D f - (g.frozenStage j).ref.D f) := by
  rw [h.frozen_stage_principal,g.frozen_stage_principal,← Complex.coe_smul]
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [map_smul,map_sub,lp.coeFn_smul,Pi.smul_apply,lp.coeFn_sub,Pi.sub_apply,
    matrixKinetic_repr,matrixKinetic_repr,kineticJet_repr,← sub_mul,smul_eq_mul,
    ← mul_assoc,← Complex.ofReal_sub,← Complex.ofReal_mul]
  congr 2
  rw [data,data,(values _ _ h.inside).2.2,(values _ _ g.inside).2.2]
  exact jet_symbol _ _ c k

theorem frozen_jet_limit (ha : ∀ n, s.Room (a n)) (hb : ∀ n, s.Room (b n))
    (ch : Chord θ a b w v) (f : UnitTorusDomain) :
    Tendsto (fun n => (θ n)⁻¹ • (((ha n).frozenStage j).ref.D f -
      ((hb n).frozenStage j).ref.D f)) atTop (𝓝 (kineticJet v.2.1 f)) := by
  have ht := ch.vel.snd_nhds.fst_nhds
  have hc : Tendsto (fun n => 4*‖kinetic (((θ n)⁻¹ • (a n-b n)).2.1 - v.2.1)‖ *
      ‖torusFreeGenerator 1 f‖) atTop (𝓝 0) := by
    have hu := ((((kinetic.continuous.tendsto _).comp (ht.sub_const v.2.1)).norm.const_mul (4:ℝ)).mul_const
      ‖torusFreeGenerator 1 f‖)
    simpa only [sub_self,map_zero,norm_zero,mul_zero,zero_mul,Function.comp_def] using hu
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
    (fun n => ?_) hc)
  rw [←jet_secant,jet_sub]
  exact kineticJet_bound _ _

end Gauge.Room
end Critical.Shield.Method.Vary

