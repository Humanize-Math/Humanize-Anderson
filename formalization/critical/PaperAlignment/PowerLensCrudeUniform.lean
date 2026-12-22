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
local instance ulLensCrudeUniform : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

/-- The order 128 and its double. The exponential price is independent of every
    subsequent clipping parameter, finite test list and calibration refinement. -/
theorem T_crude_uniform (uσ : σ ≤ 1/100)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) :
    ∀ᶠ β in 𝓝[>] (0:ℝ), ∃ p : Alarm.Selection.Parameters (1/100) (1/20000) β,
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ B in atTop, ∀ l : Alarm.Direct.List, ∀ᶠ i in atTop,
    let m := p.heatCandidate φ W B l i
    ∃ γ > (0:ℝ),
    ∀ {J θ M : ℝ}, 0 < J → 0 < θ → θ ≤ 1/5000 → 0 < M →
    ∀ᶠ n : ℕ in atTop, ∃ s : Gauge W φ m B (n:ℝ),
    ∀ {L : ℝ} {x₀ : State}, (n:ℝ) ≤ L → L ≤ (n:ℝ)+1 → Trajectory.Body.Safe β (2*J) L x₀ →
    ∃ d : Board s (-L,x₀,0) (n:ℝ) θ M,
      d.good = d.room.self_of_nhds.safe (level s (n:ℝ) θ (Tangent.Radii.count n n θ)) ∧
      Tangent.Radii.radius n n θ (Tangent.Radii.count n n θ) = Real.exp (-(n:ℝ)/100) ∧
      ∀ {a b : ℝ}, |a| ≤ (n:ℝ) → |b| ≤ (n:ℝ) → ∀ x : TangentV,
        let X := Tangent.Match.trial a b x₀.2.1 x
        let H := trialInput x₀.2.1 (n:ℝ) x
        d.ShortPointOrders hσ X 128 (Real.exp (c*n)*H) ∧
        d.AllCellOrders X 128 (Real.exp (c*n)*H) ∧ d.ShortTailOrders hσ X 128 H γ c := by
  filter_upwards [Alarm.Selection.parameters
    (by norm_num : (0:ℝ) < 1/100) (by norm_num) (by norm_num : (0:ℝ) < 1/20000)
    (by norm_num)] with β p
  refine ⟨p,historyExponent (p.base φ)+62,by linarith only [historyExponent_nonneg (p.base φ)],?_⟩
  filter_upwards [Gauge.exists_large (β:=β) W φ,eventually_gt_atTop (0:ℝ)] with B hg hb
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
  refine ⟨γ,hγ,?_⟩
  intro J θ M hJ hθ hθ' hM'
  have ht₁ : θ ≤ 1 := hθ'.trans (by norm_num)
  have hc' : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hc'.eventually hM,
    hc'.eventually (Gauge.rooms_of_safe W φ m B (2*J) hM (by positivity)),
    hc'.eventually (htr |M|),hc'.eventually (Tangent.Radii.fits hθ ht₁),
    hc'.eventually (Tangent.Radii.prepared hθ hM'),
    hc'.eventually (Tangent.Radii.regime (le_refl 0) hθ hθ')] with n hg hr ht hf hgrid hreg
  obtain ⟨s⟩ := hg
  refine ⟨s,?_⟩
  intro L x₀ hL hu hx
  have hw : (-L,x₀,(0:State)) ∈ Plate β J n := by
    change (n:ℝ) ≤ - -L ∧ - -L ≤ (⌊(n:ℝ)⌋₊:ℝ)+1 ∧ Trajectory.Body.Safe β (2*J) (- -L) x₀
    rw [neg_neg,Nat.floor_natCast]
    exact ⟨hL,hu,hx⟩
  have hw' : ∀ᶠ u in 𝓝 (-L,x₀,(0:State)), s.Room u := hr s hw.1 hw.2.1 hw.2.2
  have fit : Tangent.Radii.Fit (n:ℝ) n θ := hf le_rfl (by linarith only [s.pos])
  have hm : MeasurableSet (Set.univ : Set (ℕ → Ω)) := MeasurableSet.univ
  let d := Board.create fit p.tiny hw' (hgrid fit) hm
  have hdg := create_good_of_monotone fit p.tiny hw' (hgrid fit) hm
    (fun _ hi => d.level_le le_rfl hi hreg)
  refine ⟨d,hdg.trans (Set.inter_univ _),if_neg (lt_irrefl _),?_⟩
  intro a b ha hb x
  have hg := Real.pi_pos.trans_le hx.strength.1
  have hv := pos_of_mul_pos_left hg (Real.sqrt_nonneg _)
  have hc : x₀.2.1 * Real.sqrt L ≤ 8 :=
    hx.strength.2.trans (by linarith only [Real.pi_le_four])
  have hq := pow_le_pow_left₀ hg.le hc 2
  rw [mul_pow,Real.sq_sqrt (s.pos.le.trans hL)] at hq
  have hq' := (mul_le_mul_of_nonneg_left hL (sq_nonneg x₀.2.1)).trans
    (by linarith only [hq] : x₀.2.1^2 * L ≤ 64)
  simpa only [Nat.floor_natCast] using ht d le_rfl hreg hw hv hq' ha hb x

end Board
end Gauge
end Critical.Shield.Method.Vary
end
