import PaperAlignment.ShapeChordEnergy

/-! Fixed-mesh secants of the local test and its variational minimum. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 980000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N B : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body


namespace ShapeGauges
open MeanPath VaryMatrix Gauge
local notation "Input" => ℝ × State × State
local notation "Shape" => Set.Icc (0:ℝ) 1
variable {A : ℝ} {w u : Input} {j : ℕ}
  {F : ShapeGauges W φ ψ m B A} {r₀ r₁ : Shape} {rₐ rᵦ : ℕ → Shape}
  {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}

variable (h : (F.pinned r₀).Room w) (hj : j < F.grid.k) (z : ℕ → Ω)
local notation "τ" => F.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small

open scoped ContinuousMap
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
theorem joint_local_pair (ha : ∀ n, (F.pinned (rₐ n)).Room (a n)) (ht : Tendsto a atTop (𝓝 w))
    (hv : Tendsto (fun n => (F.pinned (rₐ n)).potentialAt j (a n) z) atTop (𝓝 ((F.pinned r₀).potentialAt j w z))) :
    (∀ r x, Tendsto (fun n => (ha n).ray j z r x) atTop (𝓝 (h.ray j z r x))) ∧
    ∀ S p, Tendsto (fun n => (ha n).value j z S p) atTop (𝓝 (h.value j z S p)) := by
  have hh (r x S p) (ε : ℝ) (he : 0 < ε) : ∀ᶠ n in atTop,
      |(ha n).ray j z r x-h.ray j z r x| ≤ ε*|h.ray j z r x| ∧
      |(ha n).value j z S p-h.value j z S p| ≤ ε*(‖p+p‖^2/(10*q.setup.δ)) := by
    filter_upwards [joint_layer_approximates h hj z ha ht hv ε he] with n hn
    obtain ⟨hl,hu⟩ := VaryMatrix.pair hn.2 hn.1 (F.grid.pos _) (mul_pos (by norm_num) q.setup.pos)
      he.le ((ha n).decision_gap hj z) (h.decision_gap hj z) r x
    exact ⟨hl,hu S p⟩
  exact ⟨fun r x => approach fun ε he => (hh r x ∅ 0 ε he).mono fun _ hn => hn.1,
    fun S p => approach fun ε he => (hh 0 0 S p ε he).mono fun _ hn => hn.2⟩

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

private theorem jet_secant (g : (F.pinned r₁).Room u) (f : UnitTorusDomain) (c : ℝ) :
    kineticJet (c • (w-u)).2.1 f =
      c • ((h.stage j).ref.D f - (g.stage j).ref.D f) := by
  rw [h.kinetic_stage,g.kinetic_stage,← Complex.coe_smul]
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [map_smul,map_sub,lp.coeFn_smul,Pi.smul_apply,lp.coeFn_sub,Pi.sub_apply,
    matrixKinetic_repr,matrixKinetic_repr,kineticJet_repr,← sub_mul,smul_eq_mul,
    ← mul_assoc,← Complex.ofReal_sub,← Complex.ofReal_mul]
  congr 2
  rw [Room.data,Room.data,(values _ _ h.inside).2.2,(values _ _ g.inside).2.2]
  exact jet_symbol _ _ c k

private theorem private_jet_limit (ha : ∀ n, (F.pinned (rₐ n)).Room (a n)) (hb : ∀ n, (F.pinned (rᵦ n)).Room (b n))
    (ch : Chord θ a b w v) (f : UnitTorusDomain) :
    Tendsto (fun n => (θ n)⁻¹ • (((ha n).stage j).ref.D f -
      ((hb n).stage j).ref.D f)) atTop (𝓝 (kineticJet v.2.1 f)) := by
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

private theorem rate_limit (ha : ∀ n, (F.pinned (rₐ n)).Room (a n)) (hb : ∀ n, (F.pinned (rᵦ n)).Room (b n))
    (ch : Chord θ a b w v) {D : UnitTorusOperator}
    (cp : Chord θ (fun n => (F.pinned (rₐ n)).potentialAt j (a n) z) (fun n => (F.pinned (rᵦ n)).potentialAt j (b n) z)
      ((F.pinned r₀).potentialAt j w z) D) (f : UnitTorusDomain) :
    Tendsto (fun n => Local.rate (decisionMatrix) ((ha n).layer j z)
        (decisionMatrix) ((hb n).layer j z) τ (θ n) f) atTop
      (𝓝 (Screen.form (kineticJet v.2.1 + D.toLinearMap.comp UnitTorusDomain.subtype) f)) := by
  have hc : Continuous (fun V : UnitTorusOperator => V (f:UnitTorusL2)) :=
    continuous_id.clm_apply continuous_const
  have hr : Continuous (fun g : UnitTorusL2 => (⟪g,(f:UnitTorusL2)⟫_ℂ).re) :=
    Complex.continuous_re.comp (continuous_id.inner continuous_const)
  have he := (private_jet_limit (j:=j) ha hb ch f).add ((hc.tendsto D).comp cp.vel)
  refine ((hr.tendsto _).comp he).congr ?_
  intro n
  simp only [Function.comp_apply,Local.rate,Local.energy,Room.layer,Screen.level,
    Screen.form,Sample.apply,(ha n).potential,(hb n).potential,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
    ← Complex.coe_smul,inner_smul_left,Complex.conj_ofReal,Complex.re_ofReal_mul,
    inner_add_left,inner_sub_left,Complex.sub_re,Complex.add_re]
  ring

include hj in
theorem joint_local_chord (ha : ∀ n, (F.pinned (rₐ n)).Room (a n)) (hb : ∀ n, (F.pinned (rᵦ n)).Room (b n))
    (ch : Chord θ a b w v) {D : UnitTorusOperator}
    (cp : Chord θ (fun n => (F.pinned (rₐ n)).potentialAt j (a n) z) (fun n => (F.pinned (rᵦ n)).potentialAt j (b n) z)
      ((F.pinned r₀).potentialAt j w z) D) (S : Set UnitTorus) (p : UnitTorusL2) :
    Chord θ (fun n => (ha n).value j z S p) (fun n => (hb n).value j z S p)
      (h.value j z S p) (h.slope j z v D S p) := by
  obtain ⟨K,hK,hm⟩ := joint_layer_rates h hj z ha hb ch cp
  refine ⟨ch.ne,(joint_local_pair h hj z ha ch.fst cp.fst).2 S p,
    (joint_local_pair h hj z hb ch.snd cp.snd).2 S p,?_⟩
  have hd := Local.derivative_limit S p (F.grid.pos _) (mul_pos (by norm_num) q.setup.pos)
    (h.decision_gap hj z) (.of_forall fun n => (ha n).decision_gap hj z) (.of_forall fun n => (hb n).decision_gap hj z)
    (joint_layer_approximates h hj z ha ch.fst cp.fst) (joint_layer_approximates h hj z hb ch.snd cp.snd)
    ch.ne hK hm (rate_limit z ha hb ch cp)
  exact hd.congr fun n => div_eq_inv_mul _ _


end ShapeGauges
end Critical.Shield.Method.Vary
end