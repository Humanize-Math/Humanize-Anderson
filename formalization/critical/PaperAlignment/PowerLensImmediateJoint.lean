import PaperAlignment.PowerLensContactCellLaw
import PaperAlignment.PowerLensContactObserve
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
local instance ulLensImmediateJoint : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

/-- Whole-law transport-order estimate upon restricting the observed motion to
    any polynomial union of later scale events. The exponents of separation
    and of the requested inverse power may be chosen after the calibration. -/
theorem T_supp_joint_motions (uσ : σ ≤ 1/100)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) :
    letI : HeatRatio := ⟨σ,hσ,uσ.trans (by norm_num)⟩
    ∀ᶠ β in 𝓝[>] (0:ℝ), ∃ p : Alarm.Selection.Parameters (1/100) (1/20000) β,
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ B in atTop, ∀ l : Alarm.Direct.List, ∀ᶠ i in atTop,
    let m := p.heatCandidate φ W B l i
    (∀ᶠ A in atTop, Nonempty (Gauge W φ m B A)) ∧
    ∃ γ > (0:ℝ), ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ a v o : ℕ, ∀ {θ : ℝ}, 0 < θ →
      ∃ κ > (0:ℝ), ∀ M : ℝ,
      ∀ᶠ N in atTop, ∀ {A C : ℝ} {s : Gauge W φ m B A} {x₀ : State}
        (d : Board s (-A,x₀,0) N θ M),
        Regime C N θ → Trajectory.Body.Safe β (2*J) A x₀ →
        Through (s.sample x₀) P (-β*A) (2*R) →
        ∀ {y : ℝ} (e : s.Shot y), y ≤ -β*A →
        s.grid.firstFace y ≤ s.grid.firstFace (-Critical.Budget.a*A) →
        Tangent.Radii.radius N A θ 0 ≤ Real.exp y →
        ∃ E, MeasurableSet E ∧
          (ν₀).real E ≤ Real.exp (-256*(2*(frozenExponent (p.heatSeed φ W B) m.H (p.weightBound φ)*A))) ∧
          packing (κ/2) ≤ A ∧
          d.MildMotionGradient e hσ (d.room.self_of_nhds.safe (s.grid.firstFace y) ∩ Eᶜ)
            κ (x₀.2.1*N^(1:ℝ)) ∧
          (∀ {ι : Type} (I : Finset ι) (T : ι → Set (ℕ → Ω)), (∀ l ∈ I, d.ScaleGate y (T l)) →
            MeasurableSet (⋃ l ∈ I, T l)) ∧
        ∀ {a₁ b₁ : ℝ}, |a₁| ≤ A → |b₁| ≤ A → ∀ x : TangentV,
          let X := Tangent.Match.trial a₁ b₁ x₀.2.1 x
          let D := trialInput x₀.2.1 ⌊A⌋₊ x
          d.ShortPointOrders hσ X 128 (Real.exp (c*A)*D) ∧
          d.AllCellOrders X 128 (Real.exp (c*A)*D) ∧ d.ShortTailOrders hσ X 128 D γ c ∧
          d.LensMotionObserved hσ X D a v o e κ (d.room.self_of_nhds.safe (s.grid.firstFace y) ∩ Eᶜ) := by
  letI : HeatRatio := ⟨σ,hσ,uσ.trans (by norm_num)⟩
  filter_upwards [T_supp_cell_motion hσ uσ W φ] with β hp
  obtain ⟨p,c,hc,hp⟩ := hp
  refine ⟨p,c,hc,?_⟩
  filter_upwards [hp,eventually_gt_atTop (0:ℝ),p.sensorSetup φ W,
    gate_small_ready W φ p.positive p.tiny 1] with B hp hb hs hg
  intro l
  filter_upwards [hp l,Trajectory.Chart.calibrated_heat φ W p FixedMass.talenti_sharp_sobolev_four
    le_rfl hb l] with i hp hi
  intro m
  have hh : 103 < m.H := by unfold m; rw [hi.1.score]; norm_num
  obtain ⟨family⟩ := hi.1.family
  obtain ⟨hM,γ,hγ,hp⟩ := hp
  refine ⟨hM,γ,hγ,?_⟩
  have hgrad := SensorSetup.mild_gradient hσ uσ (hs l i) hi.1.screens hb family
    FixedMass.talenti_sharp_sobolev_four hh hi.1.gap.le p.tiny hM
  have h₂ : Tendsto (fun r : ℝ => 2*r) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)
  filter_upwards [hp,hgrad,h₂.eventually (hg m family hh hi.1.gap.le)] with R hp hgrad hg
  filter_upwards [hp,hgrad,h₂.eventually hg] with J hp hgrad hg
  intro a v o θ hθ
  obtain ⟨κ,hκ,hgrad⟩ := hgrad zero_lt_one hθ
  refine ⟨κ,hκ,?_⟩
  intro M
  obtain ⟨U,hU⟩ := eventually_atTop.1 (hg 1)
  filter_upwards [hp a (v+2+(2*a+1)) o hθ M,hgrad M,eventually_ge_atTop (64:ℝ),
    eventually_ge_atTop (packing (κ/2)),eventually_ge_atTop (2*(16*|M|+2)),eventually_ge_atTop U,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/100)).eventually
      (eventually_ge_atTop (2*φ.radius))] with N hp hgrad hN hk hw hu hφ
  intro A C s x₀ d hreg hx hrun y e hy hi hr
  obtain ⟨hw',hg,hq⟩ := d.earlier_board_strength hx
  obtain ⟨E,hE,hE',ha,_⟩ := hgrad.2 d hw' hg hq hrun e hy hi (d.earlier_initial_padding hw' hφ hr)
  refine ⟨E,hE,hE',hk.trans d.fit.low,ha,?_,?_⟩
  · intro ι I T hT
    exact MeasurableSet.biUnion I.countable_toSet (fun l hl =>
      (hU A (hu.trans d.fit.low) d hx hrun y hy (hT l hl)).1)
  intro a₁ b₁ ha' hb' x X D
  obtain ⟨hp₀,hc₀,ht₀,hcut⟩ := hp d hreg hx hrun ha' hb' x
  have ht : Real.exp y ≤ 1 := Real.exp_le_one_iff.mpr (hy.trans
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr p.positive.le) s.pos.le))
  have hg' : x₀.2.1 ≤ 1 := by
    nlinarith only [hq,hN,mul_le_mul_of_nonneg_right hN (sq_nonneg x₀.2.1)]
  have hn := zero_lt_one.trans d.fit.positive
  refine ⟨hp₀,hc₀,ht₀,d.lens_motion_observed hσ e hreg hw hN hy ht hκ
    (hk.trans d.fit.low) (mul_nonneg hg.le (Real.rpow_nonneg hn.le _)) ?_
    ((d.room.self_of_nhds.safe_meas e.bound).inter hE.compl) ha hcut⟩
  rw [Real.rpow_one]
  exact (mul_le_of_le_one_left hn.le hg').trans d.fit.low


end Board
end Gauge
end Critical.Shield.Method.Vary
end
