import Critical.AnnulusFrozenJet

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularFrozenReadingInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


def frozenValue (j : ℕ) (z : ℕ → Ω) :=
  Local.reading (decisionMatrix) (h.frozenLayer j z) (s.grid.t (j+1))

def frozenRay (j : ℕ) (z : ℕ → Ω) (r : ℝ) (x : UnitTorus) :=
  Screen.rayleigh (decisionMatrix) (Screen.form (h.frozenLayer j z)) (s.grid.t (j+1)) (testing r x)

def frozenSlope (j : ℕ) (z : ℕ → Ω) (v : Input) (D : UnitTorusOperator)
    (S : Set UnitTorus) (p : UnitTorusL2) :=
  Local.derivative (decisionMatrix) (h.frozenLayer j z) (s.grid.t (j+1)) (δ₀) S p
    (Screen.form (kineticJet v.2.1 + D.toLinearMap.comp UnitTorusDomain.subtype))

private theorem approach {x C : ℝ} {a : ℕ → ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, |a n-x| ≤ ε*C) :
    Tendsto a atTop (𝓝 x) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  let r := ε/(1+|C|)
  have hp : 0 < r := by unfold r; positivity
  filter_upwards [h r hp] with n hn
  rw [Real.dist_eq]
  exact hn.trans_lt ((mul_lt_mul_of_pos_left
    (show C < 1+|C| by linarith only [le_abs_self C]) hp).trans_eq
      (div_mul_cancel₀ _ (by positivity)))

include hj in
theorem frozen_local_pair (ha : ∀ n, s.Room (a n)) (ht : Tendsto a atTop (𝓝 w))
    (hv : Tendsto (fun n => (ha n).frozenV j z) atTop (𝓝 (h.frozenV j z))) :
    (∀ r x, Tendsto (fun n => (ha n).frozenRay j z r x) atTop (𝓝 (h.frozenRay j z r x))) ∧
    ∀ S p, Tendsto (fun n => (ha n).frozenValue j z S p) atTop (𝓝 (h.frozenValue j z S p)) := by
  have hh (r x S p) (ε : ℝ) (he : 0 < ε) : ∀ᶠ n in atTop,
      |(ha n).frozenRay j z r x-h.frozenRay j z r x| ≤ ε*|h.frozenRay j z r x| ∧
      |(ha n).frozenValue j z S p-h.frozenValue j z S p| ≤ ε*(‖p+p‖^2/(10*q.setup.δ)) := by
    filter_upwards [frozen_approximates h hj z ha ht hv ε he] with n hn
    obtain ⟨hl,hu⟩ := VaryMatrix.pair hn.2 hn.1 (s.grid.pos _) (mul_pos (by norm_num) q.setup.pos)
      he.le ((ha n).frozen_sensor hj (restore W z)) (h.frozen_sensor hj (restore W z)) r x
    exact ⟨hl,hu S p⟩
  exact ⟨fun r x => approach fun ε he => (hh r x ∅ 0 ε he).mono fun _ hn => hn.1,
    fun S p => approach fun ε he => (hh 0 0 S p ε he).mono fun _ hn => hn.2⟩

include h in
private theorem frozen_rate_limit (ha : ∀ n, s.Room (a n)) (hb : ∀ n, s.Room (b n))
    (ch : Chord θ a b w v) {D : UnitTorusOperator}
    (cp : Chord θ (fun n => (ha n).frozenV j z) (fun n => (hb n).frozenV j z)
      (h.frozenV j z) D) (f : UnitTorusDomain) :
    Tendsto (fun n => Local.rate (decisionMatrix) ((ha n).frozenLayer j z)
        (decisionMatrix) ((hb n).frozenLayer j z) τ (θ n) f) atTop
      (𝓝 (Screen.form (kineticJet v.2.1 + D.toLinearMap.comp UnitTorusDomain.subtype) f)) := by
  have hc : Continuous (fun V : UnitTorusOperator => V (f:UnitTorusL2)) :=
    continuous_id.clm_apply continuous_const
  have hr : Continuous (fun g : UnitTorusL2 => (⟪g,(f:UnitTorusL2)⟫_ℂ).re) :=
    Complex.continuous_re.comp (continuous_id.inner continuous_const)
  have he := (frozen_jet_limit (j:=j) ha hb ch f).add ((hc.tendsto D).comp cp.vel)
  refine ((hr.tendsto _).comp he).congr ?_
  intro n
  simp only [Function.comp_apply,Local.rate,Local.energy,frozenLayer,Screen.level,
    Screen.form,Sample.apply,frozenV,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
    ← Complex.coe_smul,inner_smul_left,Complex.conj_ofReal,Complex.re_ofReal_mul,
    inner_add_left,inner_sub_left,Complex.sub_re,Complex.add_re]
  ring

include hj in
theorem frozen_local_chord (ha : ∀ n, s.Room (a n)) (hb : ∀ n, s.Room (b n))
    (ch : Chord θ a b w v) {D : UnitTorusOperator}
    (cp : Chord θ (fun n => (ha n).frozenV j z) (fun n => (hb n).frozenV j z)
      (h.frozenV j z) D) (S : Set UnitTorus) (p : UnitTorusL2) :
    Chord θ (fun n => (ha n).frozenValue j z S p) (fun n => (hb n).frozenValue j z S p)
      (h.frozenValue j z S p) (h.frozenSlope j z v D S p) := by
  obtain ⟨K,hK,hm⟩ := frozen_rates h hj z ha hb ch cp
  refine ⟨ch.ne,(frozen_local_pair h hj z ha ch.fst cp.fst).2 S p,
    (frozen_local_pair h hj z hb ch.snd cp.snd).2 S p,?_⟩
  have hd := Local.derivative_limit S p (s.grid.pos _) (mul_pos (by norm_num) q.setup.pos)
    (h.frozen_sensor hj (restore W z)) (.of_forall fun n => (ha n).frozen_sensor hj (restore W z)) (.of_forall fun n => (hb n).frozen_sensor hj (restore W z))
    (frozen_approximates h hj z ha ch.fst cp.fst) (frozen_approximates h hj z hb ch.snd cp.snd)
    ch.ne hK hm (frozen_rate_limit h z ha hb ch cp)
  exact hd.congr fun n => div_eq_inv_mul _ _

end Gauge.Room
end Critical.Shield.Method.Vary

