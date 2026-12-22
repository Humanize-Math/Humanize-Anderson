import Critical.TangentFlowSpacePairNoise
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularPairVelocityFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 750000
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


variable {k : ℕ}


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)



def VelocityCost (X : TangentV) (H : ℝ) :=
  ∀ {i} (hi : i ≤ endIndex) (l : ℕ), l ≤ s.grid.k →
    Even.Capped ν₀ 2 (d.U hi X l) (Real.exp ((historyExponent m+50)*A)*H)

theorem velocity_cost (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hp : m.Profiles) :
    ∀ᶠ N in atTop, ∀ {A θ M C : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M), d.SafeCost → A/2 ≤ -w.1 →
      ∀ (h : Regime C N θ) (hg : 0 < w.2.1.2.1)
        (hq : w.2.1.2.1^2*N ≤ 64) {a b : ℝ}, |a| ≤ N →
        |b| ≤ (2+C)*(w.2.1.2.1^2)^2 →
        ∀ (x : TangentV) {j : ℕ}, j ≤ Tangent.Radii.count N A θ →
          let z := h.geometry d.fit hg hq
          let p := z.budget h.ready
          let X := Tangent.Match.trial a b p.g x
          d.VelocityCost X (d.request p z.size x X j) := by
  obtain ⟨c,_,he⟩ := jet_uniform W φ m B hp
  obtain ⟨T,hT⟩ := eventually_atTop.1 <| he.and ((Gauge.account W φ m B).and
    ((annularGain_large 64).and ((Room.coord_small (W:=W) (B:=B) φ m).and
      (Real.tendsto_exp_atTop.eventually
        (eventually_ge_atTop (Reading.report_bound.choose * (4/β^2)))))))
  obtain ⟨R,hR⟩ := eventually_atTop.1 <| Room.coordinate_small (W:=W) (B:=B) φ m
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (4*φ.radius),
    eventually_ge_atTop (1:ℝ),eventually_ge_atTop R] with N ht hφ hn' hr'
  intro A θ M C s w d hs hl h hg hq a b ha hb x j hj z p X
  obtain ⟨hjet,_,hgain,hcoord,hr⟩ := hT A (ht.trans d.fit.low)
  have heps : d.room.self_of_nhds.data.i.ε * φ.radius < 1 / 2 := by
    let r := d.room.self_of_nhds
    have hu : r.data.i.ε = Real.exp (-(-w.1)) := record_scale r.pos w.2.1
    rw [hu,Real.exp_neg,inv_mul_lt_iff₀ (Real.exp_pos _)]
    linarith only [d.fit.low,hφ,hl,Real.add_one_le_exp (-w.1)]
  have hw : ‖w.2.1.2.1‖ ≤ 1 := by
    rw [Real.norm_eq_abs]
    exact (matched_bounds h hg hq ha hb d.fit.low).2.2
  let H := d.request p z.size x X j
  have h₀' : 0 ≤ H := by
    refine d.request_pos p ?_ x X hj
    have hn := zero_lt_one.trans_le h.ready.large
    change 0 ≤ w.2.1.2.1*N^(-1/50:ℝ)
    positivity
  have hf : ‖forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H :=
    d.trial_request h hg hq ha hb x hj
  intro k hk l hℓ
  by_cases hv : forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X = 0
  · have hb' : initialBill s (forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X)
        (Real.exp (c*A)) ≤ Real.exp ((historyExponent m+50)*A)*H := by
      rw [initialBill,hv,norm_zero,mul_zero]
      exact mul_nonneg (Real.exp_pos _).le h₀'
    obtain ⟨Y,hY,hu⟩ := d.local_128 X h₀' (hjet d hl hw X) (Real.exp_pos _).le hs
      (hcoord _ heps _) hr hgain (fun i hi => d.charge_request h hg hq x X hj hi)
      le_rfl hb' hk l hℓ
    exact ⟨Y,⟨hY.pos,hY.measured,(eLpNorm_le_eLpNorm_of_exponent_le
      (by norm_num : ((2:ℕ):ℝ≥0∞) ≤ ((128:ℕ):ℝ≥0∞)) hY.measured).trans hY.upper⟩,hu⟩
  let e := d.motion hk X
  let a := Shot.factor A (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X
  have ha' : 0 < a := Shot.factor_pos _ _ _ _
  have hx : a ≤ Real.exp (13*A)*H := by
    refine le_trans ?_ hf
    unfold a Shot.factor
    rw [if_neg hv]
    refine max_le ?_ (div_le_self (norm_nonneg _) (Real.one_le_exp_iff.mpr
      (mul_nonneg (by norm_num) s.pos.le)))
    have hh := norm_fst_le (forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X)
    change ‖-X.1‖ ≤ _ at hh
    rwa [norm_neg,Real.norm_eq_abs] at hh
  have hu := e.cost_second (hn'.trans d.fit.low) hℓ
    (hR A (hr'.trans d.fit.low) _ heps _ _ hℓ)
  refine (hu.weighted (g:=d.U hk X l) ha'.le ?_).mono ?_
  · exact .of_forall fun z => by
      change ‖a • e.response l z‖ ≤ _
      exact (_root_.norm_smul_le a (e.response l z)).trans_eq (by rw [Real.norm_of_nonneg ha'.le])
  refine (mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le).trans ?_
  rw [mul_right_comm,← Real.exp_add]
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (by linarith only [s.pos])) h₀'

end Board
end Gauge
end Critical.Shield.Method.Vary
