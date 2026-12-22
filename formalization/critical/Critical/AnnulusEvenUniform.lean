import Critical.AnnulusEvenStandard

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularEvenUniformFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 120000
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



def Scalable (d : Board s w N θ M) (X : TangentV) (H c : ℝ) : Prop :=
  ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (c*A)*H ∧
  (∀ l ≤ s.grid.k, Even.Capped ν₀ 128 (fun z => d.room.self_of_nhds.tangentJet l z
      (forward (r₀) w.2.1.2.1 X)) (Real.exp (c*A)*H)) ∧
  ∀ {k} (hk : k ≤ endIndex) (l : ℕ), l ≤ s.grid.k →
    Even.Capped ν₀ 128 (d.U hk X l) (Real.exp (c*A)*H)

theorem uniform_128 (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hp : m.Profiles) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N in atTop, ∀ {A θ M C : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M), d.SafeCost → A/2 ≤ -w.1 →
      ∀ (h : Regime C N θ) (hg : 0 < w.2.1.2.1)
        (hq : w.2.1.2.1^2*N ≤ 64) {a b : ℝ}, |a| ≤ N →
        |b| ≤ (2+C)*(w.2.1.2.1^2)^2 →
        ∀ (x : TangentV) {j : ℕ}, j ≤ Tangent.Radii.count N A θ →
          let z := h.geometry d.fit hg hq
          let p := z.budget h.ready
          let X := Tangent.Match.trial a b p.g x
          d.Scalable X (d.request p z.size x X j) c := by
  obtain ⟨c,hc,he⟩ := jet_uniform W φ m B hp
  obtain ⟨T,hT⟩ := eventually_atTop.1 <| he.and ((Gauge.account W φ m B).and
    ((annularGain_large 64).and ((Room.coord_small (W:=W) (B:=B) φ m).and
      (Real.tendsto_exp_atTop.eventually
        (eventually_ge_atTop (Reading.report_bound.choose * (4/β^2)))))))
  let v := c+historyExponent m+50
  have hc' := historyExponent_nonneg m
  refine ⟨v,by unfold v;linarith only [hc,hc'],?_⟩
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (4*φ.radius)] with N ht hφ
  intro A θ M C s w d hs hl h hg hq a b ha hb x j hj z p X
  obtain ⟨hjet,hacc,hgain,hcoord,hr⟩ := hT A (ht.trans d.fit.low)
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
  have hm {b : ℝ} (hb : b ≤ v) : Real.exp (b*A)*H ≤ Real.exp (v*A)*H :=
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hb s.pos.le)) h₀'
  have hf : ‖forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H :=
    d.trial_request h hg hq ha hb x hj
  have hi : initialBill s (forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X)
      (Real.exp (c*A)) ≤ Real.exp (v*A)*H := by
    refine (mul_le_mul (bill_price (hacc s) hc) hf (norm_nonneg _) (Real.exp_pos _).le).trans ?_
    rw [←mul_assoc,←Real.exp_add,show (c+1)*A+13*A=(c+14)*A by ring]
    exact hm (by unfold v;linarith only [hc'])
  have ht' := hjet d hl hw X
  refine ⟨hf.trans (hm (by unfold v;linarith only [hc,hc'])),fun l hℓ =>
    (ht' l hℓ).mono ((mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (kineticCost_nn s)) (norm_nonneg _)).trans hi),?_⟩
  exact fun {k} hk l hℓ => d.local_128 X h₀' ht' (Real.exp_pos _).le hs
    (hcoord _ heps _) hr hgain (fun i hi => d.charge_request h hg hq x X hj hi)
    (hm (by unfold v;linarith only [hc])) hi hk l hℓ

end Board
end Gauge
end Critical.Shield.Method.Vary

