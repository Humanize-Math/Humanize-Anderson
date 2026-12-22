import PaperAlignment.CrudeMeasured
import Critical.AnnulusFrozenExponent

/-! The moment exponents can be fixed using only the governing mesh,
decision parameters and weight bound. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance crudeExponentFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 640000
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


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)
open Room
omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem crude_jet_uniform {p : ℕ} (hn : 0 < p) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) {b : ℝ} (hb : 0 < b)
    (hp : ∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r b K) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input}
      {N θ M : ℝ} (d : Board s w N θ M), A/2 ≤ -w.1 → ‖w.2.1.2.1‖ ≤ 1 →
      ∀ X : TangentV, ∀ l ≤ s.grid.k, Even.Capped ν₀ p (fun z =>
        d.room.self_of_nhds.tangentJet l z (forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X))
        (Real.exp ((allGain m K*q.setup.loss.K+10)*A)*‖forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X‖) := by
  have hh := allGain_nn m K
  filter_upwards [Method.meshes hp q.setup,Room.weight_high hn W φ m B,
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop basisCharge)] with A hp he hC
  intro s w N θ M d hl hg X l hℓ
  have hr : RateProbes s K := by
    intro i hi y j
    refine le_trans (Method.weight_lower (Real.sqrt_pos.mpr (s.grid.pos _)) ?_ hb y _) (hp s.grid i hi y j)
    exact Real.sqrt_le_iff.mpr ⟨zero_le_one,(s.grid.unit _ hi).trans_eq (one_pow _).symm⟩
  let v := forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X
  let a := d.room.self_of_nhds
  have ha := he a d.room hl
  have h₁ : ∀ᵐ z ∂ν₀, ‖a.tangentJet l z v‖ ≤
      basisCharge * (1+allGain m K)^s.grid.k * ‖v‖ * ‖a.firstWeight z‖ := by
    refine .of_forall fun z => ?_
    rw [Real.norm_of_nonneg (a.firstWeight_nn z)]
    exact a.tangent_size hℓ hg hr z v
  have hc := basisCharge_nn
  refine (ha.capped.weighted (by positivity) h₁).mono ?_
  have h₂ : (1+allGain m K)^s.grid.k ≤ Real.exp (q.setup.loss.K*A*allGain m K) := by
    refine (pow_le_pow_left₀ (by positivity)
      ((add_comm _ _).le.trans (Real.add_one_le_exp _)) s.grid.k).trans ?_
    rw [←Real.exp_nat_mul,Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right s.grid.count hh
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul hC h₂ (by positivity) (Real.exp_pos _).le) (norm_nonneg v)) (Real.exp_pos _).le).trans_eq ?_
  rw [mul_right_comm _ ‖v‖,←Real.exp_add,←Real.exp_add]
  unfold v
  ring_nf
theorem high_uniform (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) {b : ℝ} (hb : 0 < b)
    (hp : ∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r b K)
    {p : ℕ} (hn : 0 < p) :
    ∀ᶠ N in atTop, ∀ {A θ M : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M), A/2 ≤ -w.1 → ‖w.2.1.2.1‖ ≤ 1 →
      ∀ (X : TangentV) {Y : ℝ},
        ‖forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*Y →
        scaling w A (Tangent.Radii.radius N A θ 0) X ≤ Real.exp (13*A)*Y →
        d.Higher X (2*p) Y (frozenExponent q m.H K+1) := by
  let c := allGain m K*q.setup.loss.K + 10
  have hc : 10 ≤ c := le_add_of_nonneg_left (mul_nonneg (allGain_nn m K) q.setup.loss.pos.le)
  have he := crude_jet_uniform (Nat.mul_pos (by decide : 0 < 2) hn) W φ m B hb hp
  obtain ⟨T,hT⟩ := eventually_atTop.1 <| he.and
    ((annularGain_large p).and (Room.coord_small (W:=W) (B:=B) φ m))
  let v := c+historyExponent m+52
  have hc' := historyExponent_nonneg m
  rw [frozenExponent_eq, show allGain m K*q.setup.loss.K+9+historyExponent m+52+1 = v by unfold v c;ring]
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (4*φ.radius)] with N ht hφ
  intro A θ M s w d hl hw X Y hf hs
  obtain ⟨hjet,hgain,hcoord⟩ := hT A (ht.trans d.fit.low)
  have heps : d.room.self_of_nhds.data.i.ε * φ.radius < 1 / 2 := by
    let r := d.room.self_of_nhds
    have hu : r.data.i.ε = Real.exp (-(-w.1)) := record_scale r.pos w.2.1
    rw [hu,Real.exp_neg,inv_mul_lt_iff₀ (Real.exp_pos _)]
    linarith only [d.fit.low,hφ,hl,Real.add_one_le_exp (-w.1)]
  have hy : 0 ≤ Y := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hf) (Real.exp_pos _)
  have hm {b : ℝ} (hb : b ≤ v) : Real.exp (b*A)*Y ≤ Real.exp (v*A)*Y :=
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hb s.pos.le)) hy
  refine ⟨hf.trans (hm (by unfold v;linarith only [hc,hc'])),?_,?_⟩
  · intro l hℓ
    refine (hjet d hl hw X l hℓ).mono ((mul_le_mul_of_nonneg_left hf (Real.exp_pos _).le).trans ?_)
    rw [←mul_assoc,←Real.exp_add,show c*A+13*A=(c+13)*A by ring]
    exact hm (by unfold v;linarith only [hc'])
  · intro k hk l hℓ
    refine (d.response_ceiling hn.ne' hk X (hcoord _ heps _) hgain l hℓ).mono
      ((mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le).trans ?_)
    rw [←mul_assoc,←Real.exp_add,show (historyExponent m+39)*A + 13*A =
        (historyExponent m+52)*A by ring]
    exact hm (by unfold v;linarith only [hc])
#print axioms high_uniform
end Board
end Gauge
end Critical.Shield.Method.Vary
