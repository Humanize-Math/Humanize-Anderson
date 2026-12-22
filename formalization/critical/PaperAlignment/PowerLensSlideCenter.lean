import PaperAlignment.PowerLensUniformSame
import PaperAlignment.PowerLensPrefixEntry
import PaperAlignment.PowerLensSlideData
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance lensSlideCenterFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 6000000
set_option maxRecDepth 3500
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}


open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus



open Even
variable {κ : ℝ}

open Alarm.OffBall
local notation "ind" => level s N θ
variable {χ ρ c u v : ℝ}


open Cubic.Feed (duoScale)
open Shot.Backheat Room FreeSum

set_option Elab.async false

open Shot FreeSum LinearFlow TwoLoop.Physical

open private short_error from PaperAlignment.PowerLensLaw

omit [StandardBorelSpace Ω] [Nonempty Ω] in
include d in
theorem sliding_trial_norm (hw : w ∈ Plate β J A) (h : Regime C N θ)
    (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2*N ≤ 64)
    {a b : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ A) (x : TangentV) :
    ‖Tangent.Match.trial a b w.2.1.2.1 x‖ ≤ A^6*trialInput w.2.1.2.1 N x := by
  have ht := d.origin_lower hw
  have hA := s.pos
  have h₁ : 2 ≤ A := by linarith only [s.large]
  have h₂ : 1 ≤ A := by linarith only [h₁]
  have hn := h.ready.large
  have hz : (A^2)⁻¹ ≤ w.2.1.2.1*N^(-1/50:ℝ) := by
    have h₃ : N⁻¹ ≤ N^(-1/50:ℝ) := by
      simpa only [Real.rpow_neg_one] using
        (Real.rpow_le_rpow_of_exponent_le hn (by norm_num : (-1:ℝ) ≤ -1/50))
    have h₄ : A⁻¹ ≤ w.2.1.2.1 := by rwa [← one_div,div_le_iff₀' hA]
    rw [←inv_pow,sq]
    exact mul_le_mul h₄ ((inv_anti₀ (zero_lt_one.trans_le hn) d.fit.low).trans h₃)
      (by positivity) hg.le
  have hu : ‖x‖ ≤ A^2 * trialInput w.2.1.2.1 N x := (inv_mul_le_iff₀ (by positivity : 0 < A^2)).mp
    (match_size h₂ hz x)
  have hgu : w.2.1.2.1 ≤ 1 := (h.weak hg hq).trans
    (Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num))
  have he := matched_trial h₁ ha hb ((abs_of_pos hg).le.trans (hgu.trans h₂)) x
  have he' := (he.trans (mul_le_mul_of_nonneg_left hu (sq_nonneg A)))
  exact (le_mul_of_one_le_left (norm_nonneg _) (show 1 ≤ A^2 from one_le_pow₀ h₂)).trans
    ((mul_le_mul_of_nonneg_left he' (sq_nonneg A)).trans_eq (by ring))

theorem T_onemotion_block_trials {δ : ℝ} (hδ₀ : 0 < δ) (uδ : δ ≤ 1/100)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) :
    ∀ᶠ β in 𝓝[>] (0:ℝ), ∀ᶠ B in atTop, ∃ (q : Plan β) (m : Method q.setup),
      (∀ᶠ A in atTop, Nonempty (Gauge W φ m B A)) ∧
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ θ : ℝ, 0 < θ → θ ≤ 1/5000000000 →
      ∀ L : ℝ, ∀ᶠ M in atTop, ∀ᶠ N in atTop, ∀ {A : ℝ}
      {x : State} {s : Gauge W φ m B A},
      N ≤ A → A ≤ 2*N → Trajectory.Body.Safe β (2*J) A x →
      Through (s.sample x) P (-β*A) (2*R) →
      ∃ d : Board s (-A,x,0) N θ M,
      d.good = d.room.self_of_nhds.safe (level s N θ (Tangent.Radii.count N A θ)) ∧
      ∀ {j : ℕ} (hj : j < Tangent.Radii.count N A θ) {a₁ b₁ : ℝ}, |a₁| ≤ A →
        |b₁| ≤ A → ∀ x₁ : TangentV,
        let X := Tangent.Match.trial a₁ b₁ x.2.1 x₁
        let H := trialInput x.2.1 N x₁
        |d.sourceCovariance hj.le X - d.physicalReadings.b j X| ≤ Real.exp (-8*A)*(A^6*H) ∧
        (∀ {i} (hi : i ≤ Tangent.Radii.count N A θ), d.mildFullPeak hδ₀ hi X ≠ ⊤) ∧
         Real.exp (-A)*H ≤ d.mildFullMajor hδ₀ X H j ∧
        ∀ z, Bound ν₀ 128 (d.shortCentered hδ₀ hj X z)
          (shortCost δ*(3*((N^θ)^(1/8:ℝ)*((N^θ)⁻¹*(d.mildFullPeak hδ₀ hj.le X).toReal +
            |d.sourceCovariance hj.le X|/x.2.1))) + N^(-L)*d.mildFullMajor hδ₀ X H j) := by
  have hδ₁ : δ < 1/16 := uδ.trans_lt (by norm_num)
  have hT := FixedMass.talenti_sharp_sobolev_four
  filter_upwards [Alarm.Selection.parameters
    (by norm_num : (0:ℝ) < 1/100) (by norm_num) (by norm_num : (0:ℝ) < 1/20000)
    (by norm_num)] with β p
  filter_upwards [p.sensorSetup φ W,p.restart_cover φ W hT,Gauge.exists_large (β:=β) W φ,
    width_jump_every_window W φ (historyExponent (p.base φ)) (historyExponent_nonneg _) p.tiny,
    eventually_gt_atTop (0:ℝ)]
    with B hg hcover hw hf₀ hb
  obtain ⟨d⟩ := Alarm.Direct.exists_list
  obtain ⟨i,hr,hcal,_⟩ := ((hcover d).and (Trajectory.Chart.calibrated_heat φ W p hT le_rfl hb d)).exists
  let q := p.heatSeed φ W B
  let m := p.heatCandidate φ W B d i
  have hh : 103 < m.H := by unfold m; rw [hcal.score]; norm_num
  have hδ : q.δ ≤ β := hcal.gap.le
  obtain ⟨b⟩ := hcal.family
  have hg' := hg d i
  have hw' := hw q m hcal.step
  obtain ⟨U,hU⟩ := eventually_atTop.1 (Gauge.account W φ m B)
  have hs₀ := hf₀ m (p.candidate_history φ W B d i) hg' hr hcal.screens b hh hδ hw'
    (2+6) (by norm_num) (jump_history_fit m (by norm_num) hδ (p.tiny.trans (by norm_num)))
  refine ⟨q,m,hw',?_⟩
  filter_upwards [hg'.free_source_grid hr hcal.screens hb b hcal.basis.normalized hT hh hδ p.tiny hw',hs₀] with R hf hs₀
  filter_upwards [hf,hs₀,eventually_gt_atTop (0:ℝ)] with J hf hs₀ hJ
  intro θ hθ ht L₀
  let L := L₀+12
  have ht' : θ ≤ 1/5000 := ht.trans (by norm_num)
  obtain ⟨a,c,hc,hinit⟩ := hs₀ hθ
  let C := 2*((a+6:ℕ):ℝ)+2
  have hC : 0 ≤ C := by unfold C; positivity
  filter_upwards [hf θ hθ ht,eventually_gt_atTop (0:ℝ),
    lens_relay_move W φ m hb b _ hg'.localized hh hθ (ht.trans (by norm_num)) hδ₀ (hδ₁.le.trans (by norm_num)),
    cutoff_power (L+1+1) C hc hC] with M hf hM hmove hcut
  filter_upwards [hf,free_board_exists W φ m B p.tiny (by positivity : 0 < 2*J) hθ ht' hM,hmove,hcut,
    retention W φ m B hh,charged_moment W φ m B hh,row_budget W φ m B,
    eventually_ge_atTop U,eventually_ge_atTop (8*((2+1)+B+1)+2),
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (‖obs 0‖*(4/β^2))),
    Tangent.Radii.regime (le_refl (0:ℝ)) hθ ht',power_scale (L+1+1),eventually_ge_atTop (8:ℝ),eventually_ge_atTop (shortCost δ),Real.tendsto_log_atTop.eventually (eventually_ge_atTop (100:ℝ)),
    hinit M,crude_exact_rows hδ₀ uδ W φ m B hh]
    with N hf hu hmove hcut hret hhigh hbudget hA hB' hprice hreg hp hn hnorm hlog hinit hcrude
  intro A x s ha ha' hx hS
  obtain ⟨d,hgood⟩ := hu (s:=s) ha ha' hx
  have hplate := (d.earlier_board_strength hx).1
  obtain ⟨hdata,hg,hw⟩ := hf d hgood hplate (prefix_rolling_at_base p.tiny hS)
  have hfilter : d.FilteredAtEnd := ⟨Set.univ,by rw [Set.inter_univ]; exact hgood,permitted_univ m A P⟩
  refine ⟨d,hgood,?_⟩
  intro j hj a₁ b₁ h₁ h₂ x₁ X H₀
  let E := A^6*H₀
  let Q := d.paperMajor X H₀ j
  let H := A^6*Q
  let K₁ : ℝ := 2
  obtain ⟨_,hg₀,hq⟩ := d.earlier_board_strength hx
  have hX : ‖X‖ ≤ E := d.sliding_trial_norm hplate hreg hg₀ hq h₁ h₂ x₁
  have he := (norm_nonneg _).trans hX
  have h₀' : 0 ≤ H₀ := nonneg_of_mul_nonneg_right he (pow_pos s.pos 6)
  have hQ : 0 ≤ Q := (d.charge_nn hj.le X).trans (d.charge_le_paperMajor hj.le X h₀')
  have hbudget₀ := d.trial_budget_floor hplate hreg hg₀ hq h₁ h₂ (by linarith only [hn] : 1 ≤ N) ha x₁
  let r := Tangent.Radii.radius N A θ j
  have hr₀ : Real.exp (Real.log r) = r := Real.exp_log (d.fit.pos hj.le)
  have h₃ : Real.exp (Real.log r) ≤ Tangent.Radii.radius N A θ (j+1) :=
    hr₀.le.trans (d.fit.site_le hreg (Nat.le_succ j) hj)
  let e := s.scheduled d.fit d.small hj.le
  obtain ⟨hH,hraw⟩ := d.width_raw_incoming (a:=a) (c:=c) hj X hreg
    (by linarith only [hn]) hlog h₀' (hinit d hreg hx hS hfilter hj
      (Real.log r) hr₀.symm.le h₃ e X hbudget₀)
  have hw₀ : A/2 ≤ -(-A,x,(0:State)).1 := by dsimp;linarith only [s.pos]
  have hv : Real.exp (-A)*(Real.exp (-A)*‖X‖) ≤ E := by
    have hu : Real.exp (-A) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [s.pos])
    exact (mul_le_of_le_one_left (by positivity) hu).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hu).trans hX)
  have hevel := (d.power_velocity he hv).1
  obtain ⟨hb₁,hb₂,hb₃⟩ := hbudget d hplate
  have hs := d.rowVelocity_high hj.le X (hret d hw₀ hw)
    (hhigh d hw₀ hw X hevel) hevel (by linarith only [hn,ha]) (hB'.trans ha)
    (hprice.trans (Real.exp_le_exp.mpr ha))
  have hr := d.source_covariance_close hj.le X (hU A (hA.trans ha) s)
    hb₁ hb₂ hb₃ he (by linarith only [hn,ha]) hs
    ((measureReal_mono (compl_subset_compl.mpr (d.safe _ hj))).trans hdata.rare)
  obtain ⟨hfin,hcmp⟩ := d.width_peak_higher hδ₀ hj X (hret d hw₀ hw)
    (hhigh d hw₀ hw X hevel) hevel hδ₁
  have hold := ne_of_lt (hcmp.trans_lt (lt_top_iff_ne_top.mpr hfin))
  have hcr : d.ShortPointOrders hδ₀ X 128 (Real.exp ((historyExponent m+62)*A) * trialInput x.2.1 (⌊A⌋₊:ℝ) x₁) := (hcrude d hreg hplate hg₀ hq h₁ h₂ x₁).1
  have hfull {i} (hi : i ≤ Tangent.Radii.count N A θ) : d.mildFullPeak hδ₀ hi X ≠ ⊤ :=
    d.contact_peak_finite hδ₀ hcr hi
  have hm₀ := d.mild_face_full_major hδ₀ X uδ H₀ hj.le hfull
  refine ⟨hr,hfull,(d.floor_le_paperMajor hj.le X h₀' hlog).trans hm₀,?_⟩
  have heq : d.mildFullPeak hδ₀ hj.le X = d.shortPeak hδ₀ hj X := by
    unfold mildFullPeak shortPeak
    apply iSup_congr
    intro p₀
    rw [d.short_entry_scheduled hδ₀ hj X p₀]
  rw [heq]
  have hK : 2 ≤ K₁ := le_rfl
  intro z
  have hN := zero_lt_one.trans d.fit.positive
  have hh : 0 ≤ H := (mul_nonneg (Real.exp_pos _).le he).trans hH
  have hlocal := d.incoming_of_raw hj hC hc hh hraw
  let U := N^(-(L+1+1))*H
  let Y := d.physicalReadings.D j X + U
  have hu : 0 ≤ U := by unfold U; positivity
  have hd := (d.reading_nonnegative X j hj.le).1
  have hy : 0 ≤ Y := add_nonneg hd hu
  have hu' : U ≤ Y := le_add_of_nonneg_left hd
  have hv : Real.exp (-A)*(Real.exp (-A)*‖X‖) ≤ Y := by
    have h₁ := mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg ha))
      hX (norm_nonneg _) (Real.exp_pos _).le
    exact (mul_le_mul (hp ha) (h₁.trans hH) (by positivity) (by positivity)).trans hu'
  obtain ⟨hvel,hfactor⟩ := d.power_velocity hy hv
  have hcost : 2*cutoffPrice N M C c K₁ H E ≤ N^(-80:ℝ)*Y :=
    (hcut hK he hH).trans (mul_le_mul_of_nonneg_left hu' (by positivity))
  obtain ⟨hnear,htight,hoff⟩ := d.incoming_reports hj hlocal hy hcost
  have hb := hmove d hplate hgood hdata hreg hg hw hy hvel hfactor hj
    (le_add_of_nonneg_right hu) hnear htight hoff z
  have hga : 1 ≤ x.2.1*A := by rw [mul_comm];exact d.origin_lower hplate
  have htδ : 0 ≤ shortCost δ := inv_nonneg.mpr (sq_nonneg _)
  have hpeak : d.propagationCost X j x.2.1 ≤
      (N^θ)^(1/8:ℝ)*((N^θ)⁻¹*(d.shortPeak hδ₀ hj X).toReal + |d.physicalReadings.b j X|/x.2.1) :=
    (d.peak_cost hj X hold x.2.1).trans (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hfin hcmp) (by positivity)) le_rfl) (by positivity))
  have hm := (d.power_cost hj.le X hn hθ hg ht' hu).trans
      ((add_le_add (mul_le_mul_of_nonneg_left hpeak (by norm_num)) le_rfl).trans
        (free_covariance_price hn ha (ht.trans (by norm_num)) hg hga he hH (hp le_rfl) hr))
  refine hb.mono ((mul_le_mul_of_nonneg_left hm htδ).trans ?_)
  rw [mul_add]
  refine add_le_add le_rfl ((short_error hN hh hnorm).trans ?_)
  exact (transport_error (by linarith only [hn]) s.pos.le ha' hQ L₀).trans
    (mul_le_mul_of_nonneg_left hm₀ (by positivity))


end Board
end Gauge
end Critical.Shield.Method.Vary
end
