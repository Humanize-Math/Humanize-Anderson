import PaperAlignment.CommonPhiVaryApprox

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiVaryLayersFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open Method Method.Vary Method.MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open VaryMatrix

variable {t δ : ℝ} {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}
variable {Gₐ : KineticMatrix} {hₐ : matrixCube Gₐ (1/8)}
local notation "decisionMatrix" => matrixHeat Gₐ hₐ


namespace PhiPlane
variable (h : PhiPlane s hₐ w) (hj : j < s.grid.k) (z : Space Ω)
  {H : ℕ → KineticMatrix} {hH : ∀ n, matrixCube (H n) (1/8)} (hm : Approaching H Gₐ)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "αₙ" => fun n => matrixHeat (H n) (hH n)

open private approach jet_sub jet_secant from PaperAlignment.CommonPhiLayers
include hj hm in
theorem moving_layer_rates (ha : ∀ n, PhiPlane s (hH n) (a n)) (hb : ∀ n, PhiPlane s (hH n) (b n))
    (ch : Chord θ a b w v) {D : UnitTorusOperator}
    (cp : Chord θ (fun n => (ha n).phase j z) (fun n => (hb n).phase j z)
      (h.phase j z) D) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, ∀ f, |Local.rate (matrixHeat (H n) (hH n))
      ((ha n).layer j z) (matrixHeat (H n) (hH n)) ((hb n).layer j z) τ (θ n) f| ≤
        K * Local.energy (decisionMatrix) (h.layer j z) τ f := by
  let L := ‖v‖+1+(‖D‖+1)
  let C := L*(stability s j)
  have hl : 0 < L := by unfold L; positivity
  have hc : 0 ≤ C := mul_nonneg hl.le (stability_pos s _).le
  refine ⟨2*C,by positivity,?_⟩
  have hx := moving_approximates h hj z hm ha ch.fst cp.fst 1 zero_lt_one
  have hy := moving_approximates h hj z hm hb ch.snd cp.snd 1 zero_lt_one
  filter_upwards [hx,hy,ch.ne,ch.bound,cp.bound] with n hn hm ht ht₁ ht₂
  have hp : dist (a n) (b n) ≤ |θ n| * L := by
    rw [dist_eq_norm]
    exact ht₁.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
      (abs_nonneg _))
  have hq : ‖(ha n).phase j z - (hb n).phase j z‖ ≤ |θ n| * L :=
    ht₂.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (abs_nonneg _))
  have h₁ := layer_comparison hj z (ha n) (hb n) hp hq
  rw [dist_comm] at hp
  rw [norm_sub_rev] at hq
  have h₂ := layer_comparison hj z (hb n) (ha n) hp hq
  intro f
  rw [Local.rate,abs_div,div_le_iff₀ (abs_pos.mpr ht)]
  have he : 0 ≤ |θ n| * L * (stability s j) :=
    mul_nonneg (mul_nonneg (abs_nonneg _) hl.le) (stability_pos s _).le
  unfold Local.energy C
  exact abs_sub_le_iff.mpr ⟨by linarith only [h₁ f,mul_le_mul_of_nonneg_left (hm.2 f) he],
    by linarith only [h₂ f,mul_le_mul_of_nonneg_left (hn.2 f) he]⟩

include hj hm in
theorem moving_local_pair (ha : ∀ n, PhiPlane s (hH n) (a n)) (ht : Tendsto a atTop (𝓝 w))
    (hv : Tendsto (fun n => (ha n).phase j z) atTop (𝓝 (h.phase j z))) :
    (∀ r x, Tendsto (fun n => (ha n).ray j z r x) atTop (𝓝 (h.ray j z r x))) ∧
    ∀ S p, Tendsto (fun n => (ha n).value j z S p) atTop (𝓝 (h.value j z S p)) := by
  have hh (r x S p) (ε : ℝ) (he : 0 < ε) : ∀ᶠ n in atTop,
      |(ha n).ray j z r x-h.ray j z r x| ≤ ε*|h.ray j z r x| ∧
      |(ha n).value j z S p-h.value j z S p| ≤ ε*(‖p+p‖^2/(10*q.setup.δ)) := by
    filter_upwards [moving_approximates h hj z hm ha ht hv ε he] with n hn
    obtain ⟨hl,hu⟩ := VaryMatrix.pair hn.2 hn.1 (s.grid.pos _) (mul_pos (by norm_num) q.setup.pos)
      he.le ((ha n).decision_gap hj z) (h.decision_gap hj z) r x
    exact ⟨hl,hu S p⟩
  exact ⟨fun r x => approach fun ε he => (hh r x ∅ 0 ε he).mono fun _ hn => hn.1,
    fun S p => approach fun ε he => (hh 0 0 S p ε he).mono fun _ hn => hn.2⟩

private theorem moving_private_jet_limit (ha : ∀ n, PhiPlane s (hH n) (a n)) (hb : ∀ n, PhiPlane s (hH n) (b n))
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

private theorem moving_rate_limit (ha : ∀ n, PhiPlane s (hH n) (a n)) (hb : ∀ n, PhiPlane s (hH n) (b n))
    (ch : Chord θ a b w v) {D : UnitTorusOperator}
    (cp : Chord θ (fun n => (ha n).phase j z) (fun n => (hb n).phase j z)
      (h.phase j z) D) (f : UnitTorusDomain) :
    Tendsto (fun n => Local.rate (matrixHeat (H n) (hH n)) ((ha n).layer j z)
        (matrixHeat (H n) (hH n)) ((hb n).layer j z) τ (θ n) f) atTop
      (𝓝 (Screen.form (kineticJet v.2.1 + D.toLinearMap.comp UnitTorusDomain.subtype) f)) := by
  have hc : Continuous (fun V : UnitTorusOperator => V (f:UnitTorusL2)) :=
    continuous_id.clm_apply continuous_const
  have hr : Continuous (fun g : UnitTorusL2 => (⟪g,(f:UnitTorusL2)⟫_ℂ).re) :=
    Complex.continuous_re.comp (continuous_id.inner continuous_const)
  have he := (moving_private_jet_limit (j:=j) ha hb ch f).add ((hc.tendsto D).comp cp.vel)
  refine ((hr.tendsto _).comp he).congr ?_
  intro n
  simp only [Function.comp_apply,Local.rate,Local.energy,PhiPlane.layer,Screen.level,
    Screen.form,Sample.apply,phase,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
    ← Complex.coe_smul,inner_smul_left,Complex.conj_ofReal,Complex.re_ofReal_mul,
    inner_add_left,inner_sub_left,Complex.sub_re,Complex.add_re]
  ring

include hj hm in
theorem moving_local_chord (ha : ∀ n, PhiPlane s (hH n) (a n)) (hb : ∀ n, PhiPlane s (hH n) (b n))
    (ch : Chord θ a b w v) {D : UnitTorusOperator}
    (cp : Chord θ (fun n => (ha n).phase j z) (fun n => (hb n).phase j z)
      (h.phase j z) D) (S : Set UnitTorus) (p : UnitTorusL2) :
    Chord θ (fun n => (ha n).value j z S p) (fun n => (hb n).value j z S p)
      (h.value j z S p) (h.slope j z v D S p) := by
  obtain ⟨K,hK,hh⟩ := moving_layer_rates h hj z hm ha hb ch cp
  refine ⟨ch.ne,(moving_local_pair h hj z hm ha ch.fst cp.fst).2 S p,
    (moving_local_pair h hj z hm hb ch.snd cp.snd).2 S p,?_⟩
  have hd := Local.derivative_limit S p (s.grid.pos _) (mul_pos (by norm_num) q.setup.pos)
    (h.decision_gap hj z) (.of_forall fun n => (ha n).decision_gap hj z) (.of_forall fun n => (hb n).decision_gap hj z)
    (moving_approximates h hj z hm ha ch.fst cp.fst) (moving_approximates h hj z hm hb ch.snd cp.snd)
    ch.ne hK hh (moving_rate_limit h z ha hb ch cp)
  exact hd.congr fun n => div_eq_inv_mul _ _


end PhiPlane
end Critical.Shield.Prescribed
