import PaperAlignment.PowerLensContactCell
import PaperAlignment.PowerLensContactBoundary
import Critical.TransitArcRooms
import Critical.AnnulusHeatEvent
import Critical.AnnulusPrepared
import PaperAlignment.PowerLensClosedEdge
import PaperAlignment.PowerLensCrudeRate
import PaperAlignment.PowerLensCrudeInteger

/-! Construction of the actual board, its gauge, and the original-law height at the paper's integer n. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulLensContactCellLaw : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2300000
set_option Elab.async false
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal
variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces
open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
open Shot
variable {σ : ℝ} (hσ : 0 < σ)
variable {x : UnitTorus} (X : TangentV)
local notation "fz" => s.grid.logPoint (j+1)
local notation "ft" => s.grid.t (j+1)
local notation "fr" => Real.sqrt (ft)


open Alarm.OffBall
open scoped ENNReal ProbabilityTheory

/-- Whole-law transport-order estimate upon restricting the true cell velocities to
    any polynomial union of later scale events. The exponents of separation
    and of the requested inverse power may be chosen after the calibration. -/
theorem T_supp_cell_motion (uσ : σ ≤ 1/100)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) :
    letI : HeatRatio := ⟨σ,hσ,uσ.trans (by norm_num)⟩
    ∀ᶠ β in 𝓝[>] (0:ℝ), ∃ p : Alarm.Selection.Parameters (1/100) (1/20000) β,
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ B in atTop, ∀ l : Alarm.Direct.List, ∀ᶠ i in atTop,
    let m := p.heatCandidate φ W B l i
    (∀ᶠ A in atTop, Nonempty (Gauge W φ m B A)) ∧
    ∃ γ > (0:ℝ), ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ a v o : ℕ, ∀ {θ : ℝ}, 0 < θ → ∀ M : ℝ,
      ∀ᶠ N in atTop, ∀ {A C : ℝ} {s : Gauge W φ m B A} {x₀ : State}
        (d : Board s (-A,x₀,0) N θ M),
        Regime C N θ → Trajectory.Body.Safe β (2*J) A x₀ →
        Through (s.sample x₀) P (-β*A) (2*R) →
        ∀ {a₁ b₁ : ℝ}, |a₁| ≤ A → |b₁| ≤ A → ∀ x : TangentV,
          let X := Tangent.Match.trial a₁ b₁ x₀.2.1 x
          let D := trialInput x₀.2.1 ⌊A⌋₊ x
          d.ShortPointOrders hσ X 128 (Real.exp (c*A)*D) ∧
          d.AllCellOrders X 128 (Real.exp (c*A)*D) ∧ d.ShortTailOrders hσ X 128 D γ c ∧
          d.LensMotionCut hσ X D a v o := by
  letI : HeatRatio := ⟨σ,hσ,uσ.trans (by norm_num)⟩
  filter_upwards [Alarm.Selection.parameters
    (by norm_num : (0:ℝ) < 1/100) (by norm_num) (by norm_num : (0:ℝ) < 1/20000)
    (by norm_num)] with β p
  refine ⟨p,historyExponent (p.base φ)+62,by linarith only [historyExponent_nonneg (p.base φ)],?_⟩
  let c := historyExponent (p.base φ)+62
  have hc₀ : 0 ≤ c := by unfold c; linarith only [historyExponent_nonneg (p.base φ)]
  filter_upwards [Gauge.exists_large (β:=β) W φ,eventually_gt_atTop (0:ℝ),
    gate_small_ready W φ p.positive p.tiny (256*(c+4)),p.sensorSetup φ W] with B hg hb hgates hs
  intro l
  filter_upwards [Trajectory.Chart.calibrated_heat φ W p FixedMass.talenti_sharp_sobolev_four
    le_rfl hb l] with i hi
  intro m
  have hc := hi.1
  have hh : 103 < m.H := by unfold m; rw [hc.score]; norm_num
  have hM := hg (p.heatSeed φ W B) m hc.step
  obtain ⟨family⟩ := hc.family
  obtain ⟨γ,hγ,htr⟩ := crude_exact_rates hσ uσ W φ m B family hh
  have hprice : historyExponent m = historyExponent (p.base φ) := p.candidate_history φ W B l i
  rw [hprice] at htr
  refine ⟨hM,γ,hγ,?_⟩
  have ht' : Tendsto (fun r : ℝ => 2*r) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)
  have hm := (hs l i).trial_earlier_paid hc.screens hb family
    FixedMass.talenti_sharp_sobolev_four hh hc.gap.le p.tiny hM
  filter_upwards [ht'.eventually (hgates m family hh hc.gap.le),hm] with R hgates hm
  filter_upwards [ht'.eventually hgates,hm] with J hgates hm
  intro a v o θ hθ M
  obtain ⟨T,hT⟩ := eventually_atTop.1 ((contact_price_ready (3*a+8) (v+o) hc₀ hγ).and
    (hgates (128*((↑(3*a+8):ℝ)+(↑(v+o):ℝ)+3))))
  filter_upwards [htr |M|,hm hθ M,eventually_ge_atTop T,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (100:ℝ))] with N he hm ht hn
  intro A C s x₀ d hreg hx hrun a₁ b₁ ha hb₁ x X D
  obtain ⟨hr,hgo⟩ := hT A (ht.trans d.fit.low)
  obtain ⟨hw,hg,hq⟩ := d.earlier_board_strength hx
  obtain ⟨hp,hcell,hsep⟩ := he d le_rfl hreg hw hg hq ha hb₁ x
  have hd : 0 ≤ D := nonneg_of_mul_nonneg_right
    (hp (Nat.zero_le _) (Nat.zero_le _) (s.grid.arc_left 0)).1.1 (Real.exp_pos _)
  have htrial := d.trial_budget_floor hw hreg hg hq ha hb₁
    (by linarith only [s.large,Nat.lt_floor_add_one A]) (Nat.floor_le s.pos.le) x
  have hg' : 1 ≤ A*x₀.2.1 := by
    have hu : Real.sqrt A ≤ A := Real.sqrt_le_iff.mpr
      ⟨s.pos.le,le_self_pow₀ (by linarith only [s.large]) (by decide)⟩
    exact (by linarith only [Real.two_le_pi] : 1 ≤ Real.pi).trans
      (hx.strength.1.trans ((mul_le_mul_of_nonneg_left hu hg.le).trans_eq (mul_comm _ _)))
  refine ⟨hp,hcell,hsep,d.lens_motion_cut hσ uσ hreg hn hm.1 hr hd hg hg' hp hcell ?_
    (hgo d hx hrun)⟩
  intro j hj r hr b l
  exact hm.2 d hw hg hq hrun X htrial hj hr b l

end Board
end Gauge
end Critical.Shield.Method.Vary
end
