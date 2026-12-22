import PaperAlignment.EarlierBriefLocalized
import PaperAlignment.EarlierBriefExact
import PaperAlignment.EarlierBriefDistant
import PaperAlignment.EarlierBriefAperture
import PaperAlignment.EarlierBriefRemoteDef
/-! Uniformity over bounded motion widths, with the actual short heat test throughout. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance briefLinearLocalityFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 4500000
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
open Tangent.Match Even
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {k p : ℕ} {t H c : ℝ} {X : TangentV}


open Shot Even.Pieces
local notation "rad" => Tangent.Radii.radius N A θ

set_option Elab.async false

theorem brief_linear_locality {τ : ℝ} (hτ : 0 < τ) (huτ : τ ≤ 1/100) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (family : Alarm.Family m)
    (hp : 0 < p) :
    ∃ γ D : ℝ, 0 < γ ∧ 16 ≤ D ∧ ∀ M₀ : ℝ, ∀ᶠ N in atTop, ∀ {A θ M C J : ℝ}
      {s : Gauge W φ m B A} {w : Input} (d : Board s w N θ M),
      |M| ≤ M₀ → Regime C N θ → w ∈ Plate β J A → ‖w.2.1.2.1‖ ≤ 1 →
      ∀ (X : TangentV) {H : ℝ},
        ‖forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H →
        scaling w A (Tangent.Radii.radius N A θ 0) X ≤ Real.exp (13*A)*H →
      ∀ {k} (hk : k ≤ Tangent.Radii.count N A θ) {j : ℕ} (hj : j < s.grid.k)
        {t : ℝ} (ht : t ∈ s.grid.arc j), -A ≤ t →
        (∀ i < k, Tangent.Radii.radius N A θ i ≤ Real.exp t) →
      ∀ (x : PT) (u : ℝ), D*A ≤ u → ∀ i ≤ Tangent.Radii.count N A θ,
      ∃ Y : (ℕ → Ω) → ℂ, Measurable[(OffBall.rawInfo W (Metric.closedBall x.1 (u*Real.exp t))).space] Y ∧
        ∀ r : ℕ, r ≤ 2*p →
        Bound ((ν₀).restrict (d.room.self_of_nhds.safe j)) r (fun z => d.shortRowEntry hτ hk X hj.le ht x z - Y z)
          (Real.exp (-γ*u)*d.paperMajor X H i) := by
  obtain ⟨γ,hγ,hy⟩ := Room.brief_linear_aperture hτ huτ q Ω
  obtain ⟨c,hc,he⟩ := high_moments W φ m B family.profiles hp
  obtain ⟨T,hT⟩ := eventually_atTop.1 (hy.and (switch_ready W φ m B))
  let D := max (max 16 (112/γ)) (max (max (20*m.dependency) (0:ℝ))
    (64*(c+234)/γ))
  have hd : 16 ≤ D := (le_max_left _ _).trans (le_max_left _ _)
  have he₁ : 112/γ ≤ D := (le_max_right _ _).trans (le_max_left _ _)
  have he₂ : 20*m.dependency ≤ D := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have he₄ : 64*(c+234)/γ ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨γ/64,D,by positivity,hd,?_⟩
  intro M₀
  filter_upwards [he,eventually_ge_atTop T,eventually_ge_atTop (32769:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (100:ℝ)),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).eventually
      (eventually_ge_atTop (nearThreshold m φ M₀))]
    with N h hT' hN hlog hwidth
  intro A θ M C J s w d hM' g hw hv X H hf hs k hk j hj t ht ht' hi x u hu i hl
  have hA := hN.trans d.fit.low
  have hd' := (mul_le_mul_of_nonneg_right hd s.pos.le).trans hu
  have hdecay : Real.exp ((c+233)*A-γ/32*u)*H ≤ Real.exp (-(γ/64)*u)*d.paperMajor X H i := by
    have hm := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hf) (Real.exp_pos _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (d.floor_le_paperMajor hl X hm hlog)
      (Real.exp_pos _).le)
    rw [←mul_assoc,←Real.exp_add]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hm
    linarith only [mul_le_mul_of_nonneg_left hu hγ.le,
      mul_le_mul_of_nonneg_right ((div_le_iff₀ hγ).mp he₄) s.pos.le]
  have ha : A/2 ≤ -w.1 := by linarith only [hw.1,hA]
  have hH : 0 < H := pos_of_mul_pos_right
    (lt_of_lt_of_le (Shot.factor_pos A (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X) hs) (Real.exp_pos _).le
  have hhi := h d ha hv X hf hs
  have hL : (20*m.dependency)*A*Real.exp t ≤ u*Real.exp t :=
    mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right he₂ s.pos.le).trans hu) (Real.exp_pos _).le
  have hF : nearThreshold m φ M ≤ N^(1/4:ℝ) := by
    refine le_trans ?_ hwidth
    unfold nearThreshold
    linarith only [hM',le_abs_self M₀]
  have hr := width_independent_zone (t:=t) g (nearThreshold_pos m φ M).le hF d.fit.low hd'
  have ht'' : (Real.exp t)^2 ≤ (Real.sqrt N*Real.exp t)^2 :=
    pow_le_pow_left₀ (Real.exp_pos _).le
      (le_mul_of_one_le_left (Real.exp_pos _).le (Real.one_le_sqrt.mpr d.fit.positive.le)) 2
  have hrad : Tangent.Radii.radius N A θ k ≤ Real.sqrt ((Real.sqrt N*Real.exp t)^2) := by
    rw [Real.sqrt_sq (by positivity)]
    exact d.prefix_radius g hk ht' hi
  by_cases hfull : 5 ≤ u*Real.exp t
  · obtain ⟨Y,hY,hy⟩ := d.brief_exact_local hτ g hk X hw hj ht ht'' hrad hr hL x hfull
    exact ⟨Y,hY,fun r _ => (hy r).mono (le_trans (by positivity) hdecay)⟩
  obtain ⟨h₁,h₂⟩ := hT A (hT'.trans d.fit.low)
  have hγu : 7*A ≤ γ*(u/8/2) := by
    linarith only [mul_le_mul_of_nonneg_left hu hγ.le,
      mul_le_mul_of_nonneg_right ((div_le_iff₀ hγ).mp he₁) s.pos.le]
  have he := h₁ d.room.self_of_nhds hj.le ht (h₂ s) (u/8/2)
    (by linarith only [hd']) hγu (by linarith only [hfull])
  let D := 4096*(Real.exp A^21)^11*Real.sqrt (Real.exp (-(γ*(u/8/2))))*(4*(Real.exp (c*A)*H))
  have hcost : 2*D ≤ Real.exp ((c+233)*A-γ/32*u)*H := by
    have hh : D ≤ Real.exp ((c+232)*A-γ/4*(u/8))*H :=
      separation_exp (by linarith only [hA]) hH.le
    refine (mul_le_mul (show 2 ≤ Real.exp A by linarith only [hA,Real.add_one_le_exp A])
      hh (by unfold D;positivity) (Real.exp_pos _).le).trans_eq ?_
    rw [←mul_assoc,←Real.exp_add]
    ring_nf
  suffices hh : ∃ Y : (ℕ → Ω) → ℂ, Measurable[(OffBall.rawInfo W (Metric.closedBall x.1 (u*Real.exp t))).space] Y ∧
      Bound ((ν₀).restrict (d.room.self_of_nhds.safe j)) (2*p) (fun z => d.shortRowEntry hτ hk X hj.le ht x z - Y z) (2*D) by
    obtain ⟨Y,hY,hb⟩ := hh
    refine ⟨Y,hY,?_⟩
    intro r hr
    have hsafe := d.room.self_of_nhds.safe_meas hj.le
    have hu := (((hb.mono hcost).indicator hsafe).limit hr).upper
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hsafe] at hu
    exact Bound.mono ⟨by positivity,hb.measured,hu⟩ hdecay
  by_cases hx : dist x.1 x.2 ≤ 32769*(u/8/2/32769*Real.exp t)
  · exact d.brief_localized_row hτ g hk X hw hj ht ht'' hrad hr hL x he hx
      (by linarith only [hx,dist_nonneg (x:=x.1) (y:=x.2)]) hH hhi (by omega)
  have hR : Real.exp t ≤ u/8/2/32769*Real.exp t :=
    le_mul_of_one_le_left (Real.exp_pos _).le
      ((one_le_div (by norm_num : (0:ℝ) < 32769)).mpr (by linarith only [hA,hd']))
  have hfar := d.brief_distant_row hτ hk hj ht x hhi (by omega) he hR (lt_of_not_ge hx) hH
  refine ⟨fun _ => 0,measurable_const,?_⟩
  simp only [sub_zero]
  exact (hfar.bound ((d.shortRow_measured hτ hk X hj.le ht x).mono_measure Measure.restrict_le_self)).mono
    (le_mul_of_one_le_left (by positivity) (by norm_num))



open Alarm.OffBall Room
theorem brief_interval_linear {τ : ℝ} (hτ : 0 < τ) (huτ : τ ≤ 1/100) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (family : Alarm.Family m) :
    ∃ α D : ℝ, 0 < α ∧ 16 ≤ D ∧ ∀ M₀ : ℝ, ∀ᶠ N in atTop, ∀ {A θ M C J : ℝ}
      {s : Gauge W φ m B A} {w : Input} (d : Board s w N θ M),
      |M| ≤ M₀ → Regime C N θ → w ∈ Plate β J A → ‖w.2.1.2.1‖ ≤ 1 →
      ∀ (X : TangentV) {H : ℝ},
        ‖forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H →
        scaling w A (Tangent.Radii.radius N A θ 0) X ≤ Real.exp (13*A)*H →
      ∀ {i k} (hi : i ≤ k) (hk : k ≤ Tangent.Radii.count N A θ)
        {t : ℝ} (e : s.Shot t), s.grid.firstFace t < s.grid.k → -A ≤ t →
        (∀ i < k, Tangent.Radii.radius N A θ i ≤ Real.exp t) →
        d.MildMotionRemote hτ e i k X H D α := by
  obtain ⟨α,D,hα,hD,h⟩ := brief_linear_locality hτ huτ W φ m B family (by decide : 0 < 128)
  refine ⟨α,D,hα,hD,?_⟩
  intro M₀
  filter_upwards [h M₀] with N he
  intro A θ M C J s w d hM g hw hv X H hf hs i k hi hk t e hj ht hr x u R hu hR l hl
  obtain ⟨U,hU,hU'⟩ := he d hM g hw hv X hf hs hk hj e.arc ht hr x u hu l hl
  obtain ⟨V,hV,hV'⟩ := he d hM g hw hv X hf hs (hi.trans hk) hj e.arc ht
    (fun j hj => hr j (hj.trans_le hi)) x u hu l hl
  exact ⟨_,(hU.sub hV).mono (rawInfo_mono (Metric.closedBall_subset_closedBall hR)) le_rfl,
    d.shortAnnularEntry_bound hτ e hi hk X x (by decide) (hU' _ (by decide)) (hV' _ (by decide))⟩




end Board
end Gauge
end Critical.Shield.Method.Vary
end
