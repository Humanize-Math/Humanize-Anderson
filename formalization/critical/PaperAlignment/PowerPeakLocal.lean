import Critical.TangentSlotTwin
import PaperAlignment.PowerPeakDrift
import PaperAlignment.PowerSigmaFace
import PaperAlignment.PowerSigmaRaw
import Critical.AnnulusFreeGradientTwinRegion
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 120000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
open MeanPath
variable {L R A M t ρ : ℝ} {w : Input} {s : Gauge W φ m B A} {j k : ℕ}
open Critical.Shield.Method.Vary.Gauge.Shot Alarm.OffBall


open Spatial.PulsePeak
open Spatial.Deep (Depth depth_pos)
variable [HeatRatio] [StandardBorelSpace Ω] [Nonempty Ω]
variable {rates : Contact.Rates} {e : TailRange} {ζ₀ : Depth}
variable {κ d D : ℝ} {x : State}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open Board.Green
open Tangent.Even.Pieces

omit [HeatRatio] [StandardBorelSpace Ω] [Nonempty Ω] in
theorem local_bracket {α : Type} {I : MeasurableSpace α} [m₀ : MeasurableSpace α] [StandardBorelSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ]
    (hm : I ≤ m₀) {E F G : Set α} (hF : MeasurableSet F)
    (ht : ∀ᵐ z ∂Critical.Tangent.Even.Pieces.Twin.law μ hm, (z.1 ∈ E → z.2 ∈ F) ∧ (z.2 ∈ F → z.1 ∈ G)) :
    ∃ B, MeasurableSet[I] B ∧ E ≤ᵐ[μ] B ∧ B ≤ᵐ[μ] G := by
  let X := F.indicator (fun _ => (1:ℝ))
  have hi : Integrable X μ := (integrable_const _).indicator hF
  let B := {z | 0 < (μ[X | I]) z}
  refine ⟨B,measurableSet_lt measurable_const stronglyMeasurable_condExp.measurable,?_⟩
  have hh : ∀ᵐ z ∂μ, (z ∈ E → z ∈ B) ∧ (z ∈ B → z ∈ G) := by
    filter_upwards [condExp_ae_eq_integral_condExpKernel hm hi, Measure.ae_ae_of_ae_compProd ht]
      with z hz hg
    have he : z ∈ B ↔ 0 < ∫ w, X w ∂Critical.Tangent.Even.Pieces.Twin.kernel μ hm z := by
      unfold B
      simp only [Set.mem_setOf_eq,hz]
      rfl
    constructor
    · intro hz'
      have hi' : X =ᵐ[Critical.Tangent.Even.Pieces.Twin.kernel μ hm z] (fun _ => (1:ℝ)) := hg.mono
        (fun w hw => Set.indicator_of_mem (hw.1 hz') _)
      rw [he,integral_congr_ae hi']
      simp
    intro h₁
    by_contra h₂
    have hi' : X =ᵐ[Critical.Tangent.Even.Pieces.Twin.kernel μ hm z] (fun _ => (0:ℝ)) := hg.mono
      (fun w hw => Set.indicator_of_not_mem (fun h => h₂ (hw.2 h)) _)
    rw [he,integral_congr_ae hi'] at h₁
    simp at h₁
  exact ⟨hh.mono (fun _ hx => hx.1),hh.mono (fun _ hx => hx.2)⟩
end Critical.Shield.Method.Vary.Gauge.Room
end

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 120000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
open MeanPath
variable {L R A M t ρ : ℝ} {w : Input} {s : Gauge W φ m B A} {j k : ℕ}
open Critical.Shield.Method.Vary.Gauge.Shot Alarm.OffBall


open Spatial.PulsePeak
open Spatial.Deep (Depth depth_pos)
variable [HeatRatio] [StandardBorelSpace Ω] [Nonempty Ω]
variable {rates : Contact.Rates} {e : TailRange} {ζ₀ : Depth}
variable {κ d D : ℝ} {x : State}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open Board.Green
open RealAxis.HeatSymbol Shot.Backheat
open Alarm.OffBall.Collar
open Tangent Tangent.Cylindrical Tangent.Even.Pieces
local notation "H" => UnitTorusL2
theorem matched_peak (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hp : m.Profiles) :
    ∃ D C γ : ℝ, 1 ≤ D ∧ 0 < C ∧ 0 < γ ∧ ∀ᶠ A in atTop,
    ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {j : ℕ} (hj : j < s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc j),
      Alarm.Thermal.Slender t →
      ∀ {x y : UnitTorus} {R : ℝ}, D*Real.exp t ≤ R → dist x y ≤ R/240 →
      ∀ {z z' : ℕ → Ω}, matchOn j (m.restoredTape W φ h.data.i s.grid j z)
        (m.restoredTape W φ h.data.i s.grid j z') x R →
      let a := h.contact hj.le ht
      ∀ p : UnitTorus, entrySizeRatio a (p,y) (Real.exp t) z ≤
        entrySizeRatio a (p,y) (Real.exp t) z' + C*Real.exp (-(γ*(R/Real.exp t))) := by
  obtain ⟨M,θ,hM,hθ,hm⟩ := paired_amounts W φ m B hp
  obtain ⟨D,hD,hh⟩ := form_budget q.setup hM hθ
  obtain ⟨C,γ,hC,hγ,hf⟩ := dual_drift q
  let L := Cascade.cost q.setup M 1
  have hL : 0 < L := Cascade.cost_pos q.setup hM zero_lt_one
  refine ⟨D,C*(1+L),min γ (θ/4),hD,by positivity,by positivity,?_⟩
  filter_upwards [hm] with A ha s w h j hj t ht hs x y R hR hy z z' hx a v
  have hr := Real.exp_pos t
  have hR' : 0 < R := (mul_pos (zero_lt_one.trans_le hD) hr).trans_le hR
  have hl := (s.grid.onArc hj.le ht).before
  change s.grid.t j ≤ time (-t) at hl
  rw [time,neg_neg] at hl
  have ht' := ht.2
  rw [Mesh.logPoint,min_eq_left hj] at ht'
  have hu : (Real.exp t)^2 ≤ s.grid.t (j+1) := by
    have hu := Real.exp_le_exp.mpr ht'
    rw [Real.exp_log (Real.sqrt_pos.mpr (s.grid.pos _))] at hu
    exact (Real.le_sqrt hr.le (s.grid.pos _).le).mp hu
  obtain ⟨h₁,h₂⟩ := hh s.grid hj hr hl hR
  let e := L*Real.exp (-(θ/4*(R/Real.exp t)))
  have hb (u : UnitTorusDomain) (hu' : Screen.Supported u (testing (R/5) x)) :
      (Real.exp t)^2*‖s.potentialAt j w z (u:H)-s.potentialAt j w z' (u:H)‖ ≤ e*‖(u:H)‖ := by
    have hu'' : Screen.Supported u (testing (R/4) x) :=
      hu'.mono fun _ hv hc => hv (fun hv' => hc
        (Metric.closedBall_subset_closedBall (by linarith only [hR'] : R/5 ≤ R/4) hv'))
    refine (mul_le_mul_of_nonneg_right hu (norm_nonneg _)).trans ?_
    exact ((ha h hj).potential hj hM hx h₁ hu'').trans
      (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))
  have h₄ : 0 ≤ e := by unfold e;positivity
  refine (hf h hj.le ht hj.le ht hs hR'.le hy h₄ hb v).trans (add_le_add le_rfl ?_)
  rw [mul_assoc C,add_mul,one_mul]
  have hs' : 0 ≤ R / Real.exp t := by positivity
  exact mul_le_mul_of_nonneg_left (add_le_add
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hs')))
    (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) hs')))
      hL.le)) hC.le


theorem incoming_first {t : ℝ} (hj : j < s.grid.k) (ht : t ∈ s.grid.arc j) :
    (record s.pos 0).i.ε ≤ rawFactor B * Real.exp t := by
  let i := (record s.pos 0).i
  let b := 8*(2+1+B+1)*Real.exp 2
  have hb := (s.start 0).hb
  have hd : 0 ≤ b := by unfold b; positivity
  have hi := i.positive
  have h₀ : 1/s.startTime ≤ (1/i.ε^2)*b :=
    Charge.micro_compare (by norm_num : (0:ℝ) ≤ 2+1) hb i
  rw [div_mul_eq_mul_div,one_mul,div_le_div_iff₀ s.startTime_pos (by positivity),one_mul] at h₀
  have h₁ := (FlatBoard.terminal_after hj ht).1
  have h₂ : s.startTime ≤ (Real.exp t)^2 := by
    refine s.grid.start.ge.trans ((s.grid.increasing (Nat.zero_le _) hj.le).trans ?_)
    exact (Real.sqrt_le_iff.mp h₁).2
  change i.ε ≤ Real.sqrt b * Real.exp t
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt hd]
  exact h₀.trans (mul_le_mul_of_nonneg_left h₂ hd)

theorem incoming_padding {t : ℝ} {x : State} (h : s.Room (-A,x,0)) (hj : j < s.grid.k) (ht : t ∈ s.grid.arc j)
    (hM : rawRadius φ m B < M) :
    m.padding φ h.data.i s.grid j < M*Real.exp t/2 := by
  have he : h.data.i.ε ≤ rawFactor B * Real.exp t := by
    refine le_trans (b := (record s.pos 0).i.ε) ?_ (incoming_first hj ht)
    rw [Room.data, record_scale, record_scale, neg_neg]
  have hs := (FlatBoard.terminal_after hj ht).2
  have hp := Real.exp_pos t
  have hφ := φ.radius_nonneg
  have hm := m.d.φ.radius_nonneg
  have hd := mul_lt_mul_of_pos_right hM hp
  have hf : 0 ≤ rawFactor B := Real.sqrt_nonneg _
  unfold rawRadius at hd
  unfold Method.padding
  exact max_lt (by linarith only [hd,mul_nonneg hm hp.le,mul_le_mul_of_nonneg_right he hφ])
    (by linarith only [hd,mul_nonneg (mul_nonneg hf hφ) hp.le,mul_le_mul_of_nonneg_right hs hm])

end Critical.Shield.Method.Vary.Gauge.Room
end

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 120000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
open MeanPath
variable {L R A M t ρ : ℝ} {w : Input} {s : Gauge W φ m B A} {j k : ℕ}
open Critical.Shield.Method.Vary.Gauge.Shot Alarm.OffBall


open Spatial.PulsePeak
open Spatial.Deep (Depth depth_pos)
variable [HeatRatio] [StandardBorelSpace Ω] [Nonempty Ω]
variable {rates : Contact.Rates} {e : TailRange} {ζ₀ : Depth}
variable {κ d D : ℝ} {x : State}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open Board.Green
open RealAxis.HeatSymbol Shot.Backheat
open Alarm.OffBall.Collar
open Tangent Tangent.Cylindrical Tangent.Even.Pieces

theorem finite_enclosure (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ)
    (hp : m.Profiles) (hD : 0 < D) (hd : 0 < d) :
    ∃ M > 0, ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {x : State}
      (h : s.Room (-A,x,0)) {j : ℕ} {t : ℝ} (hj : j < s.grid.k) (ht : t ∈ s.grid.arc j),
      Alarm.Thermal.Slender t → ∀ u : UnitTorus,
      ∃ E, MeasurableSet[(rawInfo W (Metric.closedBall u (M*Real.exp t))).space] E ∧
        {z | Hot (h.contact hj.le ht) z u (Real.exp t) D d} ≤ᵐ[ν₀] E ∧
        E ≤ᵐ[ν₀] {z | Hot (h.contact hj.le ht) z u (Real.exp t) D (d/4)} := by
  obtain ⟨K,C,c,hK,hC,hc,hmatch⟩ := matched_peak W φ m B hp
  have he := (Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hc))).const_mul C
  rw [mul_zero] at he
  obtain ⟨L,hL,h₀,h₁,hcost⟩ := ((eventually_ge_atTop (240*D)).and
    ((eventually_ge_atTop K).and ((eventually_gt_atTop (rawRadius φ m B)).and
      (he.eventually (gt_mem_nhds (by positivity : 0 < d/4)))))).exists
  have hl : 0 < L := lt_of_lt_of_le (by positivity) hL
  refine ⟨2*L,by positivity,?_⟩
  filter_upwards [hmatch] with A ha s x h j t hj ht hs u
  let a := h.contact hj.le ht
  let r := Real.exp t
  have hr : 0 < r := Real.exp_pos _
  let T := m.restoredTape W φ h.data.i s.grid j
  have hl' : rawRadius φ m B < 2*L := by linarith
  have hpad : L*r + m.padding φ h.data.i s.grid j ≤ (2*L)*r := by
    have hh := h.incoming_padding hj ht hl'
    unfold r
    linarith only [hh]
  have hi := h.twin_region hj u hpad
  have hg {z z' : ℕ → Ω} (hh : matchOn j (T z) (T z') u (L*r)) {e : UnitTorus × UnitTorus}
      (hx : dist e.2 u < D*r) : entrySizeRatio a e r z ≤ entrySizeRatio a e r z' + d/4 := by
    have hxy : dist u e.2 ≤ L*r/240 := by
      refine (dist_comm _ _).le.trans (hx.le.trans ?_)
      linarith only [mul_le_mul_of_nonneg_right hL hr.le]
    refine (ha h hj ht hs (mul_le_mul_of_nonneg_right h₀ hr.le) hxy hh e.1).trans
      (add_le_add le_rfl ?_)
    rw [show L*r/Real.exp t = L by unfold r;field_simp]
    exact (show C*Real.exp (-(c*L)) < d/4 from hcost).le
  refine local_bracket (rawInfo W (Metric.closedBall u (2*L*r))).le
    (hot_measurable a u r D (d/2)) ?_
  filter_upwards [hi] with z hz
  constructor
  · rintro ⟨e,h₁,h₂,h₃⟩
    change d < entrySizeRatio a e r z.1 at h₃
    refine ⟨e,h₁,h₂,?_⟩
    change d/2 < entrySizeRatio a e r z.2
    linarith only [hd,h₃,hg (z:=z.1) (z':=z.2) hz (e:=e) h₂]
  rintro ⟨e,h₁,h₂,h₃⟩
  change d/2 < entrySizeRatio a e r z.2 at h₃
  refine ⟨e,h₁,h₂,?_⟩
  change d/4 < entrySizeRatio a e r z.1
  have hx : matchOn j (T z.2) (T z.1) u (L*r) := fun i v hv => (hz i v hv).symm
  linarith only [h₃,hg (z:=z.2) (z':=z.1) hx (e:=e) h₂]
end Critical.Shield.Method.Vary.Gauge.Room
end
