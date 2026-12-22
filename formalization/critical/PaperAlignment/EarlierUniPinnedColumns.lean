import PaperAlignment.EarlierUniPinned
import PaperAlignment.EarlierUniRaw

/-! Uniform deterministic locality for gate columns and the returned heat columns on raw input fibers. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierUniPinnedColumns : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 3100000
set_option Elab.async false

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


namespace Room
open Shot VaryMatrix
open Frozen.Reference (insertion slope)
variable (h : s.Room w)

local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
open RealAxis.HeatSymbol


open Shot.Backheat
open scoped ContinuousMap
variable {x : UnitTorus} {R M γ : ℝ} {f : UnitTorusDomain}

open Alarm.OffBall.Collar



open Tangent Tangent.Cylindrical Tangent.Even.Pieces
variable [StandardBorelSpace Ω]

open Shot.Thermal Board

open Channel

theorem pinned_columns (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (family : Alarm.Family m) :
    ∃ D K C γ T α : ℝ, 1 ≤ D ∧ 0 < K ∧ 0 < C ∧ 0 < γ ∧ 0 < T ∧ 0 < α ∧ ∀ᶠ A in atTop,
    ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {k : ℕ} (hk : k < s.grid.k) {x : UnitTorus} {U r : ℝ}, 0 < r →
      Real.sqrt (s.grid.t k) ≤ r → D*r ≤ U → 3*(U/4) + m.padding φ h.data.i s.grid k ≤ U →
      ∀ᶠ p in pinned W (testing U x),
        h.EarlierFocusedWindow k x p.1 p.2 U K C γ (T*Real.exp (-(α*(U/r)))) := by
  obtain ⟨D,T,α,hD,hT,hα,hm⟩ := matched_selected W φ m B family.profiles
  obtain ⟨b,K,hb,hp⟩ := family.profiles
  obtain ⟨C,d,hC,hd,hf⟩ := frozen_ritz (W:=W) (φ:=φ) (B:=B) q.setup.pos hb K
  let δ := 10*q.setup.δ
  have hδ : 0 < δ := mul_pos (by norm_num) q.setup.pos
  refine ⟨4*D, |K|+1, Real.sqrt (C/δ)+|K|/δ, d/2,T,α/4,by linarith only [hD],
    by positivity,by positivity,by positivity,hT,by positivity,?_⟩
  have hπ : ∀ᶠ r : ℝ in 𝓝[>] 0, 2*Real.pi*r ≤ 1 := by
    have hh : Tendsto (fun r : ℝ => 2*Real.pi*r) (𝓝[>] 0) (𝓝 (2*Real.pi*0)) :=
      (continuous_const.mul continuous_id').continuousWithinAt
    exact (hh.eventually (gt_mem_nhds (by simp : 2*Real.pi*(0:ℝ) < 1))).mono
      fun _ hx => le_of_lt hx
  filter_upwards [hm,Method.meshes (hπ.and hp) q.setup] with A ha hu s w h k hk x U r hr ht hR hu'
  have hD₁ : 0 < D := zero_lt_one.trans_le hD
  have hU : 0 < U := (by positivity : 0 < 4*D*r).trans_le hR
  filter_upwards [h.pinned_region hk x hu'] with p hx j hj' hj a hxa t r₁ l f
  have hr₁ : 0 < r₁ := Real.sqrt_pos.mpr (s.grid.pos _)
  have hu₁ : r₁ ≤ r := (Real.sqrt_le_sqrt (s.grid.increasing hj' hk.le)).trans ht
  obtain ⟨hπ',hl⟩ := hu s.grid j hj
  have hz := hf rfl h hj (Frozen.cube hδ q.setup.small) h.frozen_above hπ' hl
  obtain ⟨h₁,h₂⟩ := hz p.1 a l
  obtain ⟨h₃,h₄⟩ := hz p.2 a l
  refine ⟨h₁.trans ((le_abs_self K).trans (le_add_of_nonneg_right zero_le_one)),
    earlier_probe_column (h.chosenStage hj p.1) hδ hr₁ hC h₁ h₂,
    earlier_probe_column (h.chosenStage hj p.2) hδ hr₁ hC h₃ h₄,?_⟩
  have he := (h.shared_read hj'.le hx).shrink (y:=a) (ρ:=U/4)
    (by linarith only [hxa])
  have ht₀ : D*r₁ ≤ U/4 := by
    linarith only [mul_le_mul_of_nonneg_left hu₁ (zero_le_one.trans hD),hR]
  refine (ha h hj ht₀ he l).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) hT.le) (s.grid.pos _).le)
  rw [show α/4*(U/r) = α*(U/4/r) by ring]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) hr₁ hu₁) hα.le

theorem pinned_gates (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (family : Alarm.Family m) :
    ∃ D J₀ L κ γ α : ℝ, 16 ≤ D ∧ 0 < J₀ ∧ 0 < L ∧ 0 < κ ∧ 0 < γ ∧ 0 < α ∧ ∀ᶠ A in atTop,
    ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {k : ℕ} (hk : k < s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc k),
      ∀ {x : UnitTorus} {U : ℝ}, D*Real.exp t ≤ U →
      3*(U/4) + m.padding φ h.data.i s.grid k ≤ U →
      ∀ᶠ p in pinned W (testing U x),
        h.EarlierReturnGates k x p.1 p.2 U J₀ L κ γ
          (Real.exp (-(α*(U/2/Real.exp t)))) := by
  obtain ⟨D,K,C,δ,F,η,hD,_,hC,hδ,hF,hη,hf⟩ := pinned_columns W φ m B family
  obtain ⟨M,θ,hM,hθ,hm⟩ := paired_amounts W φ m B family.profiles
  obtain ⟨J₀,G,hJ,hG,hw⟩ := earlier_focus_grid m family
  obtain ⟨L,κ,γ,α,hL,hκ,hγ,hα,hg⟩ := earlier_focused_bill q hC hF hη hδ hG hM (half_pos hθ)
  refine ⟨max D 16,J₀,L,κ,γ,α,le_max_right _ _,hJ,hL,hκ,hγ,hα,?_⟩
  filter_upwards [hf,hm,hw,eventually_ge_atTop (2:ℝ)] with A hf hm hw hA s w h k hk t ht x U hR hu
  have hr := Real.exp_pos t
  have h₁ := (mul_le_mul_of_nonneg_right (le_max_left D 16) hr.le).trans hR
  have h₂ := (mul_le_mul_of_nonneg_right (le_max_right D 16) hr.le).trans hR
  have h₃ : 0 ≤ U := by linarith only [h₂,hr]
  have ht' := (s.grid.onArc hk.le ht).before
  change s.grid.t k ≤ time (-t) at ht'
  rw [time,neg_neg] at ht'
  have ht₀ := Real.sqrt_le_iff.mpr ⟨hr.le,ht'⟩
  have hR₀ : 0 ≤ U/2/Real.exp t := by positivity
  filter_upwards [hf h hk hr ht₀ h₁ hu,
    h.pinned_region hk x (show U/2 + m.padding φ h.data.i s.grid k ≤ U by linarith only [hu,h₃])]
      with p hf hh j hj' hj i hi u h₀ b t₁ r hb hb' a ha hz hz' l
  obtain ⟨_,hcol,hcol',hd⟩ := hf j hj' hj a (by rw [dist_comm];linarith only [ha,h₃]) l
  obtain ⟨ht₁,hπ,hw'⟩ := hw s.grid j hj
  have hw₀ := hw' b.positive hb hb' l a
  let f := (m.probes r).p l a
  have h₄ := hg h hi hj h₀ hA hb ht₁ hπ a f p.1 hR₀ hw₀ hz hcol
  have h₅ := hg h hi hj h₀ hA hb ht₁ hπ a f p.2 hR₀ hw₀ hz' hcol'
  have he : Real.exp (-(α*(U/2/Real.exp t))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  intro σ hσ
  refine h.earlier_focused_core hj (hi.trans hj.le) h₀ hL hκ hγ (Real.exp_pos _) he ht₁
    h₄.1 h₅.1 (h₄.2 p.2 hz' hcol' ?_ ?_) hσ
  · refine hd.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg ?_)) hF.le) (s.grid.pos _).le)
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (half_le_self h₃) hr.le) hη.le
  intro l' hl' y hy
  have hj₁ : l' < k := (Finset.mem_Ico.mp hl').2.trans hj'
  have hr' : r ≤ Real.exp t := (Real.sqrt_le_sqrt (s.grid.increasing hj' hk.le)).trans ht₀
  refine (hm h hk).earlier_inner hk hM hθ hh ht (by linarith only [h₂])
    (by linarith only [ha]) l' hj₁ y (hy.trans (add_le_add ?_ le_rfl))
  refine (mul_le_mul_of_nonneg_left hr' (by positivity : 0 ≤ U/2/Real.exp t/10)).trans_eq ?_
  field_simp <;> ring

theorem pinned_warm_inputs (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hp : m.Profiles) :
    ∃ D C γ : ℝ, 1 ≤ D ∧ 0 < C ∧ 0 < γ ∧ ∀ᶠ A in atTop,
    ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {j : ℕ} (hj : j < s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc j),
      Alarm.Thermal.Slender t →
      ∀ {x : UnitTorus} {R U : ℝ}, D*Real.exp t ≤ R →
      R + m.padding φ h.data.i s.grid j ≤ U →
      let a := h.contact hj.le ht
      let F := C*Real.exp (-(γ*(R/Real.exp t)))/a.S
      ∀ᶠ p in pinned W (testing U x),
        Board.EarlierOn x R (a.b.V p.2-a.b.V p.1) F ∧
        ∀ y, dist x y ≤ R/240 →
          ‖a.G p.2 (normalPulse a y) - a.G p.1 (normalPulse a y)‖ ≤ F := by
  obtain ⟨D,L,θ,hD,hL,hθ,hf⟩ := matched_forms W φ m B hp
  obtain ⟨C,δ,hC,hδ,hg⟩ := drift_twin_columns q
  let γ := min θ δ
  let K := L + 2*C*(1+L)
  have hk : 0 < K := by unfold K; positivity
  have hk' : L ≤ K := le_add_of_nonneg_right (by positivity)
  have hγ : 0 < γ := by unfold γ; positivity
  refine ⟨D,K,γ,hD,hk,hγ,?_⟩
  filter_upwards [hf] with A he s w h j hj t ht hs x R U hR hu a F
  have hr := Real.exp_pos t
  have hr' := (mul_pos (zero_lt_one.trans_le hD) hr).trans_le hR
  have ha := a.positive
  have hb := a.base_pos
  have ht' : a.S = (Real.exp t)^2 := by change time (-t) = _;rw [time,neg_neg]
  have h₀ : a.S ≤ 1 := ht'.trans_le (pow_le_one₀ hr.le hs.1)
  have h₁ : a.base⁻¹ ≤ 2/a.S := by
    rw [le_div_iff₀ ha, inv_mul_le_iff₀ hb, mul_comm]
    exact Tangent.Reading.base_lower a h₀
  let η := R/Real.exp t
  have hη : 0 ≤ η := div_nonneg hr'.le hr.le
  let E := Real.exp (-(γ*η))
  have hl : Real.exp (-(θ*η)) ≤ E :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hη))
  have hd : Real.exp (-(δ*η)) ≤ E :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) hη))
  filter_upwards [h.pinned_region hj x hu] with p hm
  have hv := he h hj ht hR hm
  constructor
  · intro f hc
    exact (hv f hc).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul hk' hl (Real.exp_pos _).le hk.le) ha.le) (norm_nonneg _))
  intro y hy
  let J := L*Real.exp (-(θ*η))
  have hj' : 0 ≤ J := by unfold J; positivity
  have hc : ∀ u : UnitTorusDomain, Screen.Supported u (testing (R/5) x) →
      (Real.exp t)^2*‖s.potentialAt j w p.2 (u:H)-s.potentialAt j w p.1 (u:H)‖ ≤ J*‖(u:H)‖ := by
    intro u hU
    have hh := hv u hU
    rw [h.potential,h.potential,← ht']
    rw [ContinuousLinearMap.sub_apply] at hh
    exact (mul_le_mul_of_nonneg_left hh ha.le).trans_eq (by
      change a.S*(J/a.S*‖(u:H)‖) = _
      field_simp)
  have h₂ := hg h hj.le ht hs hr'.le hy hj' hc (warm_pos a.positive) rfl
  rw [normalPulse,map_smul,map_smul,←smul_sub,norm_smul,Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  have he' : Real.exp (-(δ*η))+J ≤ (1+L)*E := by
    rw [add_mul,one_mul]
    exact add_le_add hd (mul_le_mul_of_nonneg_left hl hL.le)
  refine (mul_le_mul h₁ (h₂.trans (mul_le_mul_of_nonneg_left he' hC.le))
    (norm_nonneg _) (by positivity)).trans ?_
  have hh : 2*C*(1+L) ≤ K := le_add_of_nonneg_left hL.le
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hh (show 0 ≤ E from (Real.exp_pos _).le)) ha.le)
  ring


theorem pinned_raw_inputs {σ : ℝ} (hσ : 0 < σ) (hσ' : σ ≤ 1/100) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hp : m.Profiles) :
    ∃ D C γ : ℝ, 1 ≤ D ∧ 0 < C ∧ 0 < γ ∧ ∀ᶠ A in atTop,
    ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {j : ℕ} (hj : j < s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc j),
      Alarm.Thermal.Slender t →
      ∀ {x : UnitTorus} {R U : ℝ}, D*Real.exp t ≤ R →
      R + m.padding φ h.data.i s.grid j ≤ U →
      let a := h.contact hj.le ht
      let F := C*Real.exp (-(γ*(R/Real.exp t)))/a.S
      ∀ᶠ p in pinned W (testing U x),
        Board.EarlierOn x R (a.b.V p.2-a.b.V p.1) F ∧
        ∀ y, dist x y ≤ R/240 →
          ‖a.G p.2 (shortNormal a hσ y) - a.G p.1 (shortNormal a hσ y)‖ ≤ F := by
  obtain ⟨D,L,θ,hD,hL,hθ,hf⟩ := matched_forms W φ m B hp
  obtain ⟨C,δ,hC,hδ,hg⟩ := brief_drift_columns hσ hσ' q
  let γ := min θ δ
  let K := L + 2*C*(1+L)
  have hk : 0 < K := by unfold K; positivity
  have hk' : L ≤ K := le_add_of_nonneg_right (by positivity)
  have hγ : 0 < γ := by unfold γ; positivity
  refine ⟨D,K,γ,hD,hk,hγ,?_⟩
  filter_upwards [hf] with A he s w h j hj t ht hs x R U hR hu a F
  have hr := Real.exp_pos t
  have hr' := (mul_pos (zero_lt_one.trans_le hD) hr).trans_le hR
  have ha := a.positive
  have hb := a.base_pos
  have ht' : a.S = (Real.exp t)^2 := by change time (-t) = _;rw [time,neg_neg]
  have h₀ : a.S ≤ 1 := ht'.trans_le (pow_le_one₀ hr.le hs.1)
  have h₁ : a.base⁻¹ ≤ 2/a.S := by
    rw [le_div_iff₀ ha, inv_mul_le_iff₀ hb, mul_comm]
    exact Tangent.Reading.base_lower a h₀
  let η := R/Real.exp t
  have hη : 0 ≤ η := div_nonneg hr'.le hr.le
  let E := Real.exp (-(γ*η))
  have hl : Real.exp (-(θ*η)) ≤ E :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hη))
  have hd : Real.exp (-(δ*η)) ≤ E :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) hη))
  filter_upwards [h.pinned_region hj x hu] with p hm
  have hv := he h hj ht hR hm
  constructor
  · intro f hc
    exact (hv f hc).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul hk' hl (Real.exp_pos _).le hk.le) ha.le) (norm_nonneg _))
  intro y hy
  let J := L*Real.exp (-(θ*η))
  have hj' : 0 ≤ J := by unfold J; positivity
  have hc : ∀ u : UnitTorusDomain, Screen.Supported u (testing (R/5) x) →
      (Real.exp t)^2*‖s.potentialAt j w p.2 (u:H)-s.potentialAt j w p.1 (u:H)‖ ≤ J*‖(u:H)‖ := by
    intro u hU
    have hh := hv u hU
    rw [h.potential,h.potential,← ht']
    rw [ContinuousLinearMap.sub_apply] at hh
    exact (mul_le_mul_of_nonneg_left hh ha.le).trans_eq (by
      change a.S*(J/a.S*‖(u:H)‖) = _
      field_simp)
  have h₂ := hg h hj.le ht hs hr'.le hy hj' hc (mul_pos hσ a.positive) rfl
  rw [shortNormal,map_smul,map_smul,←smul_sub,norm_smul,Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  have he' : Real.exp (-(δ*η))+J ≤ (1+L)*E := by
    rw [add_mul,one_mul]
    exact add_le_add hd (mul_le_mul_of_nonneg_left hl hL.le)
  refine (mul_le_mul h₁ (h₂.trans (mul_le_mul_of_nonneg_left he' hC.le))
    (norm_nonneg _) (by positivity)).trans ?_
  have hh : 2*C*(1+L) ≤ K := le_add_of_nonneg_left hL.le
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hh (show 0 ≤ E from (Real.exp_pos _).le)) ha.le)
  ring


theorem pinned_drift_inputs {σ : ℝ} (hσ : 0 < σ) (hσ' : σ ≤ 1/100) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hp : m.Profiles) :
    ∃ (D : ℝ) (g : EarlierDrift), 1 ≤ D ∧ ∀ᶠ A in atTop,
    ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {j : ℕ} (hj : j < s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc j),
      Alarm.Thermal.Slender t →
      ∀ {x : UnitTorus} {R U : ℝ}, D*Real.exp t ≤ R →
      R + m.padding φ h.data.i s.grid j ≤ U →
      ∀ᶠ p in pinned W (testing U x), g.briefTest hσ h hj.le ht R x p.1 p.2 := by
  obtain ⟨D,C,η,hD,hC,hη,hf⟩ := pinned_raw_inputs hσ hσ' W φ m B hp
  obtain ⟨M,θ,hM,hθ,hm⟩ := paired_amounts W φ m B hp
  obtain ⟨L,κ,γ,α,hL,hκ,hγ,hα,hg⟩ := brief_drift_return q hσ hσ' hC hη hM (half_pos hθ)
  let g : EarlierDrift := ⟨L,κ,γ,α,hL,hκ,hγ,hα⟩
  refine ⟨max D 8,g,hD.trans (le_max_left _ _),?_⟩
  filter_upwards [hf,hm,eventually_ge_atTop (2:ℝ)] with A hf hm hA s w h j hj t ht hs x R U hR hu
  have hr := Real.exp_pos t
  have h₁ := (mul_le_mul_of_nonneg_right (le_max_left D 8) hr.le).trans hR
  have h₂ := (mul_le_mul_of_nonneg_right (le_max_right D 8) hr.le).trans hR
  have h₃ : 0 ≤ R := by linarith only [h₂,hr]
  filter_upwards [hf h hj ht hs h₁ hu,h.pinned_region hj x hu] with p hf hh i hi u h₀ b a hb y hy hz hz'
  have ha := hg h hi hj.le h₀ ht hA hs hb y p.1 hz
  have hb' := hg h hi hj.le h₀ ht hA hs hb y p.2 hz'
  refine ⟨ha.1,hb'.1,ha.2 h₃ p.2 hz' ?_ ?_⟩
  · rw [norm_sub_rev]
    exact hf.2 y hy
  intro l hl
  exact (hm h hj).earlier_inner hj hM hθ hh ht h₂ hy l (Finset.mem_Ico.mp hl).2
variable [Nonempty Ω]
theorem pinned_rate_layers (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (family : Alarm.Family m) {K u₀ : ℝ} (g : SensorSetup W φ m B K u₀) :
    ∃ D G L α : ℝ, 1 ≤ D ∧ 1 ≤ G ∧ 1 ≤ L ∧ 0 < α ∧ ∀ᶠ A in atTop,
    ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {k : ℕ} (hk : k < s.grid.k), A ≤ -w.1 →
      ∀ {x : UnitTorus} {R U r : ℝ}, 0 < r → Real.sqrt (s.grid.t k) ≤ r →
        D*r ≤ R → 3*R + m.padding φ h.data.i s.grid k ≤ U →
      ∀ᶠ p in pinned W (testing U x),
      ∀ {n t : ℕ} (ht : t ≤ s.grid.k), k ≤ t → ∀ {γ c C ξ : ℝ}, 22 ≤ ξ →
        h.TightAt ht p.1 n K γ c C ξ → h.TightAt ht p.2 n K γ c C ξ →
        p.1 ∈ h.safe k → p.2 ∈ h.safe k →
      ∀ j, ∀ hj : j < k, ∀ y : UnitTorus, dist y x ≤ 2*R →
        h.SensorPair (hj.trans hk) p.1 p.2 y K A (Real.exp (saving γ n*A)) (Real.exp (-(focusedExponent m)*A)) G L
          (earlierRateScale α (focusedExponent m) A (R/r)) := by
  obtain ⟨D,T,γ,hD,hT,hγ,hp⟩ := close_probes W φ m B family.profiles
  obtain ⟨G,hG⟩ := pair_differential ψ_smooth 2
  obtain ⟨L,hL⟩ := family.probe_differential (K^2/(10*q.setup.δ))
  let α := γ/8
  have ha : 0 < α := by unfold α; positivity
  refine ⟨max D (2*|K| *T/α),G,L,α,hD.trans (le_max_left _ _),hG.positive,(hL 1).positive,ha,?_⟩
  filter_upwards [focused_upgrade g,hp,plane_universal (W:=W) (B:=B) φ m,eventually_ge_atTop (64:ℝ),
    eventually_ge_atTop (2*|K| *T)] with A hup hp hplane hA hK s w h k hk hw x R U r hr ht hR hu
  have hD₁ := (mul_le_mul_of_nonneg_right (le_max_left D (2*|K| *T/α)) hr.le).trans hR
  have hR₁ := (mul_nonneg (zero_le_one.trans hD) hr.le).trans hD₁
  have he := (le_div_iff₀ hr).mpr hR
  have he' : 2*|K| *T ≤ α*(R/r) :=
    (div_le_iff₀' ha).mp ((le_max_right _ _).trans he)
  filter_upwards [h.pinned_region hk x hu] with p hx n t ht' hkt γ₁ c C ξ₀ hξ₀ p₁ p₂ hz hz' j hj y hy
  let ξ := focusedExponent m
  have hξ : 22 ≤ ξ := by unfold ξ focusedExponent;linarith only [historyExponent_nonneg m]
  let c₀ := earlierRateScale α ξ A (R/r)
  have hc : 1 ≤ c₀ := Real.one_le_exp_iff.mpr (le_min (by positivity)
    (mul_nonneg (by linarith only [hξ]) s.pos.le))
  have hc' : 2*|K| *T ≤ c₀ := by
    refine le_trans (le_min he' (hK.trans (le_mul_of_one_le_left s.pos.le (by linarith only [hξ] : 1 ≤ ξ-21)))) ?_
    exact le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _)
  have hp₁ : c₀^8 ≤ Real.exp (γ*(R/r)) := by
    unfold c₀ earlierRateScale
    rw [←Real.exp_nat_mul,Real.exp_le_exp]
    norm_num
    unfold α
    linarith only [min_le_left (γ/8*(R/r)) ((ξ-21)*A)]
  have he₁ := hp h hk.le (a:=x) (b:=x) hr ht hD₁ (by rw [dist_self]; positivity)
    hp₁ hx (hj.trans hk) hj y hy
  refine earlier_rate_pair hk.le hj p₁.1 hL hG hz hz' (hup h _ (p₁.2.1.panels _ (hj.trans_le hkt)))
    (hup h _ (p₂.2.1.panels _ (hj.trans_le hkt))) he₁ hT.le hc hc' ?_
  have hcost := hplane h hw (coord 1) (coord_le _) K p₁.1
  have hs : Real.exp (-(6*A)) ≤ s.grid.t (j+1) := by
    have hu := (one_div_le_one_div_of_le s.startTime_pos (s.grid.first _ (hj.trans hk))).trans hcost.delay
    rw [Real.exp_neg,← one_div,div_le_iff₀ (Real.exp_pos _),mul_comm]
    exact (div_le_iff₀ (s.grid.pos _)).mp hu
  have h₀ : 4 ≤ Real.exp A := by linarith only [Real.add_one_le_exp A,hA]
  have h₁ : c₀ ≤ Real.exp ((ξ-21)*A) := Real.exp_le_exp.mpr (min_le_right _ _)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul h₀ h₁ (zero_le_one.trans hc) (Real.exp_pos _).le)
    (Real.exp_pos _).le).trans (le_trans ?_ hs)
  change Real.exp A * Real.exp ((ξ-21)*A) * Real.exp (-ξ*A) ≤ _
  rw [←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
  linarith only [s.pos]

end Room
end Gauge
end Critical.Shield.Method.Vary
