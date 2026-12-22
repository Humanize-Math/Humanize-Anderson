import PaperAlignment.PowerLensTransportRaw
import PaperAlignment.PowerLensRangeProbe
import PaperAlignment.PowerLensRelay
import PaperAlignment.PowerCrudeFreeCovariant
import PaperAlignment.PowerCrudeFreeCovPrice
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance lensRangeResultFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000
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

/-- At moment order 128 both endpoints of the estimate are evaluated with
the same physical heat fraction δ. The full noise law is used throughout. -/
theorem T_onemotion_range_heat (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) :
    ∀ᶠ β in 𝓝[>] (0:ℝ), ∀ᶠ B in atTop, ∃ (q : Plan β) (m : Method q.setup),
      (∀ᶠ A in atTop, Nonempty (Gauge W φ m B A)) ∧
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ θ : ℝ, 0 < θ → θ ≤ 1/5000000000 →
    ∀ δ L C c : ℝ, ∀ hδ₀ : 0 < δ, δ < 1/16 → 0 ≤ C → 0 < c → ∀ᶠ M in atTop, ∀ᶠ N in atTop, ∀ {A : ℝ} {x : State} {s : Gauge W φ m B A},
      N ≤ A → A ≤ 2*N → Trajectory.Body.Safe β J A x →
      Through (s.rolling A x) P (-A/100) (2*R) →
      ∃ d : Board s (-A,x,0) N θ M,
      d.good = d.room.self_of_nhds.safe (level s N θ (Tangent.Radii.count N A θ)) ∧
      ∀ {j : ℕ} (hj : j < Tangent.Radii.count N A θ) {X : TangentV} {E : ℝ},
        ‖X‖ ≤ E →
        |d.sourceCovariance hj.le X - d.physicalReadings.b j X| ≤ Real.exp (-8*A)*E ∧
        ∀ {H K₁ : ℝ}, Real.exp (-N)*E ≤ H → 2 ≤ K₁ →
        d.ShortIncoming hδ₀ hj X C c K₁ H E →
        d.shortPeak hδ₀ hj X ≠ ⊤ ∧
        ∀ z, Bound ν₀ 128 (d.shortCentered hδ₀ hj X z)
          (shortCost δ*(3*((N^θ)^(1/8:ℝ)*((N^θ)⁻¹*(d.shortPeak hδ₀ hj X).toReal +
            |d.sourceCovariance hj.le X|/x.2.1))) + N^(-L)*H) := by
  have hT := FixedMass.talenti_sharp_sobolev_four
  filter_upwards [Alarm.Selection.parameters
    (by norm_num : (0:ℝ) < 1/100) (by norm_num) (by norm_num : (0:ℝ) < 1/20000)
    (by norm_num)] with β p
  filter_upwards [p.sensorSetup φ W,p.restart_cover φ W hT,Gauge.exists_large (β:=β) W φ,eventually_gt_atTop (0:ℝ)]
    with B hg hcover hw hb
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
  refine ⟨q,m,hw',?_⟩
  filter_upwards [hg'.free_source_grid hr hcal.screens hb b hcal.basis.normalized hT hh hδ p.tiny hw'] with R hf
  filter_upwards [hf,eventually_gt_atTop (0:ℝ)] with J hf hJ
  intro θ hθ ht δ L C c hδ₀ hδ₁ hC hc
  have ht' : θ ≤ 1/5000 := ht.trans (by norm_num)
  filter_upwards [hf θ hθ ht,eventually_gt_atTop (0:ℝ),
    lens_relay_move W φ m hb b _ hg'.localized hh hθ (ht.trans (by norm_num)) hδ₀ (hδ₁.le.trans (by norm_num)),
    cutoff_power (L+1+1) (C+8) (show 0 < min (c/2) (1/64) by positivity)
      (by positivity),eventually_ge_atTop (1:ℝ)] with M hf hM hmove hcut hM₀
  filter_upwards [hf,free_board_exists W φ m B p.tiny hJ hθ ht' hM,hmove,hcut,
    retention W φ m B hh,charged_moment W φ m B hh,row_budget W φ m B,
    eventually_ge_atTop U,eventually_ge_atTop (8*((2+1)+B+1)+2),
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (‖obs 0‖*(4/β^2))),
    Tangent.Radii.regime (le_refl (0:ℝ)) hθ ht',power_scale (L+1+1),eventually_ge_atTop (8:ℝ),eventually_ge_atTop (shortCost δ),eventually_ge_atTop (Real.exp 1)]
    with N hf hu hmove hcut hret hhigh hbudget hA hB' hprice hreg hp hn hnorm hexp
  intro A x s ha ha' hx hS
  obtain ⟨d,hgood⟩ := hu (s:=s) ha ha' hx
  have hplate := plate_grow hJ.le hx
  obtain ⟨hdata,hg,hw⟩ := hf d hgood hplate hS
  refine ⟨d,hgood,?_⟩
  intro j hj X E hX
  have he := (norm_nonneg _).trans hX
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
  refine ⟨hr,?_⟩
  intro H K₁ hH hK hraw
  refine ⟨(d.range_peak hδ₀ hj hδ₁ hraw).1,?_⟩
  intro z
  have hN := zero_lt_one.trans d.fit.positive
  have hh : 0 ≤ H := (mul_nonneg (Real.exp_pos _).le he).trans hH
  have hℓ : 1 ≤ M*Real.log N := one_le_mul_of_one_le_of_one_le hM₀
    ((Real.le_log_iff_exp_le hN).mpr hexp)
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
  have hcost : 2*cutoffPrice N M (C+8) (min (c/2) (1/64)) K₁ H E ≤ N^(-80:ℝ)*Y :=
    (hcut hK he hH).trans (mul_le_mul_of_nonneg_left hu' (by positivity))
  obtain ⟨hnear,htight,hoff⟩ := d.range_reports hδ₀ hj hδ₁ hraw hℓ hC hc hh hy hcost
  have hb := hmove d hplate hgood hdata hreg hg hw hy hvel hfactor hj
    (le_add_of_nonneg_right hu) hnear htight hoff z
  have hga : 1 ≤ x.2.1*A := by rw [mul_comm];exact d.origin_lower hplate
  have htδ : 0 ≤ shortCost δ := inv_nonneg.mpr (sq_nonneg _)
  have hm := (d.power_cost hj.le X hn hθ hg ht' hu).trans
      ((add_le_add (mul_le_mul_of_nonneg_left (d.range_peak_cost hδ₀ hj hδ₁ hraw x.2.1) (by norm_num)) le_rfl).trans
        (free_covariance_price hn ha (ht.trans (by norm_num)) hg hga he hH (hp le_rfl) hr))
  refine hb.mono ((mul_le_mul_of_nonneg_left hm htδ).trans ?_)
  rw [mul_add]
  exact add_le_add le_rfl (short_error hN hh hnorm)


end Board
end Gauge
end Critical.Shield.Method.Vary
end
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance lensRangeTrialFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2500000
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

/-- The trial form for every annular index. The spatial decay estimates
before the step may be supplied on the raw spatial sigma-algebra. -/
theorem T_onemotion_range_trial (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) :
    ∀ᶠ β in 𝓝[>] (0:ℝ), ∀ᶠ B in atTop, ∃ (q : Plan β) (m : Method q.setup),
      (∀ᶠ A in atTop, Nonempty (Gauge W φ m B A)) ∧
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ θ : ℝ, 0 < θ → θ ≤ 1/5000000000 →
      ∀ δ L C c C₀ : ℝ, ∀ hδ₀ : 0 < δ, δ < 1/16 → 0 ≤ C → 0 < c → 0 ≤ C₀ →
      ∀ᶠ M in atTop, ∀ᶠ N in atTop, ∀ {A : ℝ} {x : State} {s : Gauge W φ m B A},
      N ≤ A → A ≤ 2*N → Trajectory.Body.Safe β J A x →
      Through (s.sample x) P (-β*A) (2*R) →
      ∃ d : Board s (-A,x,0) N θ M,
      d.good = d.room.self_of_nhds.safe (level s N θ (Tangent.Radii.count N A θ)) ∧
      ∀ {j : ℕ} (hj : j < Tangent.Radii.count N A θ) {a₁ b₁ : ℝ}, |a₁| ≤ N →
        |b₁| ≤ (2+C₀)*(x.2.1^2)^2 → ∀ x₁ : TangentV,
        let X := Tangent.Match.trial a₁ b₁ x.2.1 x₁
        let E := trialInput x.2.1 N x₁
        |d.sourceCovariance hj.le X - d.physicalReadings.b j X| ≤ Real.exp (-8*A)*(A^6*E) ∧
        ∀ {H K₁ : ℝ}, Real.exp (-N)*E ≤ H → 2 ≤ K₁ →
        d.PrefixRawIncoming hδ₀ hj X C c K₁ H E →
        d.shortPeak hδ₀ hj X ≠ ⊤ ∧
        ∀ z, Bound ν₀ 128 (d.shortCentered hδ₀ hj X z)
          (shortCost δ*(3*((N^θ)^(1/8:ℝ)*((N^θ)⁻¹*(d.shortPeak hδ₀ hj X).toReal +
            |d.sourceCovariance hj.le X|/x.2.1))) + N^(-L)*H) := by
  filter_upwards [T_onemotion_range_heat W φ,
    (nhdsWithin_le_nhds (ge_mem_nhds (by norm_num : (0:ℝ) < 1/100000000)) :
      ∀ᶠ β in 𝓝[>] (0:ℝ), β ≤ 1/100000000)] with β hp hβ
  filter_upwards [hp] with B hp
  obtain ⟨q,m,hM,he⟩ := hp
  refine ⟨q,m,hM,?_⟩
  filter_upwards [he] with R he
  filter_upwards [he] with J he
  intro θ hθ ht δ L C c C₀ hδ₀ hδ₁ hC hc hC₀
  filter_upwards [he θ hθ ht δ (L+12) C c hδ₀ hδ₁ hC hc] with M he
  filter_upwards [he,Tangent.Radii.regime hC₀ hθ (ht.trans (by norm_num)),
    eventually_ge_atTop (2:ℝ)] with N he hreg hn
  intro A x s ha hb hx hS
  have hS' := prefix_rolling_at_base hβ hS
  obtain ⟨d,hgood,hg⟩ := he (s:=s) ha hb hx hS'
  refine ⟨d,hgood,?_⟩
  intro j hj a₁ b₁ h₁ h₂ x₁ X E
  obtain ⟨hw,hg₀,hq⟩ := d.earlier_board_strength (J:=J/2) (x:=x) (by rwa [show 2*(J/2)=J by ring])
  have hX : ‖X‖ ≤ A^6*E := d.prefix_trial_norm hw hreg hg₀ hq h₁ h₂ x₁
  have he' : 0 ≤ E := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hX) (pow_pos s.pos 6)
  obtain ⟨hcov,htr⟩ := hg hj hX
  refine ⟨hcov,?_⟩
  intro H K₁ hH hK hraw
  have hh := (mul_nonneg (Real.exp_pos _).le he').trans hH
  obtain ⟨hpeak,hstep⟩ := htr (transport_lower A hH) hK
    (d.transport_raw_data hδ₀ hj X hreg hC hh he' hraw)
  exact ⟨hpeak,fun z => (hstep z).mono (add_le_add le_rfl (transport_error hn s.pos.le hb hh L))⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
end
