import PaperAlignment.CommonPhiHistory
import Critical.MeterPath

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiLayersFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

structure PhiPlane (s : Gauge W φ m B A) {Gₐ : KineticMatrix}
    (hₐ : matrixCube Gₐ (1/8)) (w : Input) : Prop extends Position s w where

namespace PhiPlane
variable (h : PhiPlane s hₐ w)

def stage (j : ℕ) := (h.allowed.phiStrip hₐ).pre j
def phase (j : ℕ) (z : Space Ω) := (h.stage j).V z
def layer (j : ℕ) (z : Space Ω) := (h.stage j).A z

theorem decision_gap (hj : j < s.grid.k) (z : Space Ω) :
    Screen.Lower (decisionMatrix) (Screen.form (h.layer j z)) (s.grid.t (j+1)) (10*q.setup.δ) :=
  h.allowed.phiLower hₐ hj.le z (s.grid.step j hj).1 (s.grid.drift j hj).2

def stability (s : Gauge W φ m B A) (j : ℕ) :=
  17 * (s.reserve+1) * (s.grid.t (j+1)/(10*q.setup.δ))

theorem stability_pos (s : Gauge W φ m B A) (j : ℕ) : 0 < stability s j := by
  have hd := q.setup.pos
  have ht := s.grid.pos (j+1)
  have hn := s.reserve_pos
  unfold stability
  positivity

variable (hj : j < s.grid.k) (z : Space Ω)
local notation "τ" => s.grid.t (j+1)

include hj in
theorem layer_comparison (h : PhiPlane s hₐ w) (g : PhiPlane s hₐ u) {ε : ℝ} (hd : dist w u ≤ ε)
    (hv : ‖h.phase j z - g.phase j z‖ ≤ ε) :
    Above (decisionMatrix) (h.layer j z) (decisionMatrix) (g.layer j z) τ (ε * stability s j) := by
  have hp := s.reserve_pos
  have he := dist_nonneg.trans hd
  have hk : ‖w.2.1.2.2-u.2.1.2.2‖*s.reserve ≤ ε*(s.reserve+1) :=
    mul_le_mul (Position.kinetic_dist.trans hd) (le_add_of_nonneg_right zero_le_one) hp.le he
  have hv' := hv.trans (le_mul_of_one_le_right he (le_add_of_nonneg_left hp.le))
  rw [show ε*stability s j = 17 * (ε*(s.reserve+1)) * (τ/(10*q.setup.δ)) by
    unfold stability; ring]
  exact Allowed.phiGateCompare hₐ h.allowed g.allowed hj z hk hv'

include hj in
theorem layer_approximates (ha : ∀ n, PhiPlane s hₐ (a n)) (ht : Tendsto a atTop (𝓝 w))
    (hv : Tendsto (fun n => (ha n).phase j z) atTop (𝓝 (h.phase j z))) :
    Local.Approximates (decisionMatrix) (h.layer j z) (fun _ => (decisionMatrix))
      (fun n => (ha n).layer j z) τ := by
  intro ε he
  let C := (stability s j)
  have hc : 0 < C := stability_pos s _
  have hp : 0 < ε/C := div_pos he hc
  filter_upwards [Metric.tendsto_nhds.mp ht _ hp,
    (tendsto_iff_norm_sub_tendsto_zero.mp hv).eventually (gt_mem_nhds hp)] with n hn hm
  have h₁ := layer_comparison hj z (ha n) h hn.le hm.le
  rw [dist_comm] at hn
  rw [norm_sub_rev] at hm
  have h₂ := layer_comparison hj z h (ha n) hn.le hm.le
  rw [div_mul_cancel₀ _ hc.ne'] at h₁ h₂
  exact ⟨h₂,h₁⟩

include hj in
theorem layer_rates (ha : ∀ n, PhiPlane s hₐ (a n)) (hb : ∀ n, PhiPlane s hₐ (b n))
    (ch : Chord θ a b w v) {D : UnitTorusOperator}
    (cp : Chord θ (fun n => (ha n).phase j z) (fun n => (hb n).phase j z)
      (h.phase j z) D) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, ∀ f, |Local.rate (decisionMatrix)
      ((ha n).layer j z) (decisionMatrix) ((hb n).layer j z) τ (θ n) f| ≤
        K * Local.energy (decisionMatrix) (h.layer j z) τ f := by
  let L := ‖v‖+1+(‖D‖+1)
  let C := L*(stability s j)
  have hl : 0 < L := by unfold L; positivity
  have hc : 0 ≤ C := mul_nonneg hl.le (stability_pos s _).le
  refine ⟨2*C,by positivity,?_⟩
  have hx := layer_approximates h hj z ha ch.fst cp.fst 1 zero_lt_one
  have hy := layer_approximates h hj z hb ch.snd cp.snd 1 zero_lt_one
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

#print axioms layer_rates
end PhiPlane
end Critical.Shield.Prescribed
end

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiReadPairFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ

def value (h : PhiPlane s hₐ w) (j : ℕ) (z : Space Ω) :=
  Local.reading (decisionMatrix) (h.layer j z) (s.grid.t (j+1))

def ray (h : PhiPlane s hₐ w) (j : ℕ) (z : Space Ω) (r : ℝ) (x : UnitTorus) :=
  Screen.rayleigh (decisionMatrix) (Screen.form (h.layer j z)) (s.grid.t (j+1)) (testing r x)

def slope (h : PhiPlane s hₐ w) (j : ℕ) (z : Space Ω) (v : Input) (D : UnitTorusOperator)
    (S : Set UnitTorus) (p : UnitTorusL2) :=
  Local.derivative (decisionMatrix) (h.layer j z) (s.grid.t (j+1)) (10*q.setup.δ) S p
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
theorem local_pair (ha : ∀ n, PhiPlane s hₐ (a n)) (ht : Tendsto a atTop (𝓝 w))
    (hv : Tendsto (fun n => (ha n).phase j z) atTop (𝓝 (h.phase j z))) :
    (∀ r x, Tendsto (fun n => (ha n).ray j z r x) atTop (𝓝 (h.ray j z r x))) ∧
    ∀ S p, Tendsto (fun n => (ha n).value j z S p) atTop (𝓝 (h.value j z S p)) := by
  have hh (r x S p) (ε : ℝ) (he : 0 < ε) : ∀ᶠ n in atTop,
      |(ha n).ray j z r x-h.ray j z r x| ≤ ε*|h.ray j z r x| ∧
      |(ha n).value j z S p-h.value j z S p| ≤ ε*(‖p+p‖^2/(10*q.setup.δ)) := by
    filter_upwards [layer_approximates h hj z ha ht hv ε he] with n hn
    obtain ⟨hl,hu⟩ := VaryMatrix.pair hn.2 hn.1 (s.grid.pos _) (mul_pos (by norm_num) q.setup.pos)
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

private theorem jet_secant (g : PhiPlane s hₐ u) (f : UnitTorusDomain) (c : ℝ) :
    kineticJet (c • (w-u)).2.1 f =
      c • ((h.stage j).ref.D f - (g.stage j).ref.D f) := by
  obtain ⟨hg,he⟩ := h.allowed.phiSymbol hₐ j
  obtain ⟨hg',he'⟩ := g.allowed.phiSymbol hₐ j
  unfold stage
  rw [he,he',← Complex.coe_smul]
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [map_smul,map_sub,lp.coeFn_smul,Pi.smul_apply,lp.coeFn_sub,Pi.sub_apply,
    matrixKinetic_repr,matrixKinetic_repr,kineticJet_repr,← sub_mul,smul_eq_mul,
    ← mul_assoc,← Complex.ofReal_sub,← Complex.ofReal_mul]
  congr 2
  exact jet_symbol _ _ c k

private theorem private_jet_limit (ha : ∀ n, PhiPlane s hₐ (a n)) (hb : ∀ n, PhiPlane s hₐ (b n))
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

private theorem rate_limit (ha : ∀ n, PhiPlane s hₐ (a n)) (hb : ∀ n, PhiPlane s hₐ (b n))
    (ch : Chord θ a b w v) {D : UnitTorusOperator}
    (cp : Chord θ (fun n => (ha n).phase j z) (fun n => (hb n).phase j z)
      (h.phase j z) D) (f : UnitTorusDomain) :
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
  simp only [Function.comp_apply,Local.rate,Local.energy,PhiPlane.layer,Screen.level,
    Screen.form,Sample.apply,phase,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
    ← Complex.coe_smul,inner_smul_left,Complex.conj_ofReal,Complex.re_ofReal_mul,
    inner_add_left,inner_sub_left,Complex.sub_re,Complex.add_re]
  ring

include hj in
theorem local_chord (ha : ∀ n, PhiPlane s hₐ (a n)) (hb : ∀ n, PhiPlane s hₐ (b n))
    (ch : Chord θ a b w v) {D : UnitTorusOperator}
    (cp : Chord θ (fun n => (ha n).phase j z) (fun n => (hb n).phase j z)
      (h.phase j z) D) (S : Set UnitTorus) (p : UnitTorusL2) :
    Chord θ (fun n => (ha n).value j z S p) (fun n => (hb n).value j z S p)
      (h.value j z S p) (h.slope j z v D S p) := by
  obtain ⟨K,hK,hm⟩ := layer_rates h hj z ha hb ch cp
  refine ⟨ch.ne,(local_pair h hj z ha ch.fst cp.fst).2 S p,
    (local_pair h hj z hb ch.snd cp.snd).2 S p,?_⟩
  have hd := Local.derivative_limit S p (s.grid.pos _) (mul_pos (by norm_num) q.setup.pos)
    (h.decision_gap hj z) (.of_forall fun n => (ha n).decision_gap hj z) (.of_forall fun n => (hb n).decision_gap hj z)
    (layer_approximates h hj z ha ch.fst cp.fst) (layer_approximates h hj z hb ch.snd cp.snd)
    ch.ne hK hm (rate_limit h z ha hb ch cp)
  exact hd.congr fun n => div_eq_inv_mul _ _


#print axioms local_chord
end PhiPlane
end Critical.Shield.Prescribed
