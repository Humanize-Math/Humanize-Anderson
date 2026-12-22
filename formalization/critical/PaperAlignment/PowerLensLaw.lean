import PaperAlignment.PowerLensRelay
import PaperAlignment.PowerCrudeFreeCovariant
import PaperAlignment.PowerCrudeFreeCovPrice
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance lensLawFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

private theorem short_error {L N H t : ℝ} (hn : 0 < N) (hh : 0 ≤ H) (ht : t ≤ N) :
    t*(N^(-(L+1))*H) ≤ N^(-L)*H := by
  refine (mul_le_mul_of_nonneg_right ht (by positivity)).trans_eq ?_
  rw [← mul_assoc]
  rw [show N * N^(-(L+1)) = N^(-L) by
        calc
          _ = N^((1:ℝ)+(-(L+1))) := by rw [Real.rpow_add hn,Real.rpow_one]
          _ = _ := by ring_nf]

/-- One step at the moment order used for the transport argument. Both
the incoming supremum and covariance are for the unconditioned noise law.
Any prescribed inverse power is obtained after choosing the cutoff. -/
theorem T_onemotion_short_law (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) :
    ∀ᶠ β in 𝓝[>] (0:ℝ), ∀ᶠ B in atTop, ∃ (q : Plan β) (m : Method q.setup),
      (∀ᶠ A in atTop, Nonempty (Gauge W φ m B A)) ∧
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ θ : ℝ, 0 < θ → θ ≤ 1/5000000000 →
    ∀ δ L C c : ℝ, ∀ hδ₀ : 0 < δ, δ ≤ 1 → 0 ≤ C → 0 < c → ∀ᶠ M in atTop, ∀ᶠ N in atTop, ∀ {A : ℝ} {x : State} {s : Gauge W φ m B A},
      N ≤ A → A ≤ 2*N → Trajectory.Body.Safe β J A x →
      Through (s.rolling A x) P (-A/100) (2*R) →
      ∃ d : Board s (-A,x,0) N θ M,
      d.good = d.room.self_of_nhds.safe (level s N θ (Tangent.Radii.count N A θ)) ∧
      ∀ {j : ℕ} (hj : j < Tangent.Radii.count N A θ) {X : TangentV} {E : ℝ},
        ‖X‖ ≤ E →
        (∀ p : PT, Bound ν₀ 256 (d.sourceEntry hj X p)
          (Real.exp ((2*(historyExponent m+54))*N)*E)) ∧
        d.sourcePeak hj X ≠ ⊤ ∧
        |d.sourceCovariance hj.le X - d.physicalReadings.b j X| ≤ Real.exp (-8*A)*E ∧
        ∀ {H K₁ : ℝ}, Real.exp (-N)*E ≤ H → 2 ≤ K₁ →
        d.RawIncoming hj X C c K₁ H E →
        ∀ z, Bound ν₀ 128 (d.shortCentered hδ₀ hj X z)
          (shortCost δ*(3*((N^θ)^(1/8:ℝ)*((N^θ)⁻¹*(d.sourcePeak hj X).toReal +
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
    lens_relay_move W φ m hb b _ hg'.localized hh hθ (ht.trans (by norm_num)) hδ₀ hδ₁,
    cutoff_power (L+1+1) C hc hC] with M hf hM hmove hcut
  filter_upwards [hf,free_board_exists W φ m B p.tiny hJ hθ ht' hM,hmove,hcut,
    retention W φ m B hh,charged_moment W φ m B hh,row_budget W φ m B,
    eventually_ge_atTop U,eventually_ge_atTop (8*((2+1)+B+1)+2),
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (‖obs 0‖*(4/β^2))),
    Tangent.Radii.regime (le_refl (0:ℝ)) hθ ht',power_scale (L+1+1),eventually_ge_atTop (8:ℝ),eventually_ge_atTop (shortCost δ)]
    with N hf hu hmove hcut hret hhigh hbudget hA hB' hprice hreg hp hn hnorm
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
  have hent := fun z : PT => d.sourceEntry_high hj X z (hret d hw₀ hw)
    (hhigh d hw₀ hw X hevel) hevel (by linarith only [ha,hn]) ha'
  have hfin := d.sourcePeak_finite hj X hent
  obtain ⟨hb₁,hb₂,hb₃⟩ := hbudget d hplate
  have hs := d.rowVelocity_high hj.le X (hret d hw₀ hw)
    (hhigh d hw₀ hw X hevel) hevel (by linarith only [hn,ha]) (hB'.trans ha)
    (hprice.trans (Real.exp_le_exp.mpr ha))
  have hr := d.source_covariance_close hj.le X (hU A (hA.trans ha) s)
    hb₁ hb₂ hb₃ he (by linarith only [hn,ha]) hs
    ((measureReal_mono (compl_subset_compl.mpr (d.safe _ hj))).trans hdata.rare)
  refine ⟨hent,hfin,hr,?_⟩
  intro H K₁ hH hK hraw z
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
  have hm := (d.power_cost hj.le X hn hθ hg ht' hu).trans
      ((add_le_add (mul_le_mul_of_nonneg_left (d.peak_cost hj X hfin x.2.1) (by norm_num)) le_rfl).trans
        (free_covariance_price hn ha (ht.trans (by norm_num)) hg hga he hH (hp le_rfl) hr))
  refine hb.mono ((mul_le_mul_of_nonneg_left hm htδ).trans ?_)
  rw [mul_add]
  exact add_le_add le_rfl (short_error hN hh hnorm)


end Board
end Gauge
end Critical.Shield.Method.Vary
end
