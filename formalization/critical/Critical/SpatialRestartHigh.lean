import Critical.SpatialRestartComparison

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialRestartHighFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000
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



open Shot.Backheat Room

variable {i l n f o : ℕ} {η b ε D κ c : ℝ}
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => s.grid.t (l+1)
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)
local notation "E₀" => Real.exp (c*A)*H

open Even
variable {E : Set (ℕ → Ω)} {a v : ℕ} {u γ : ℝ}
local notation "μ₀" => Measure.restrict (ν₀) (Room.frozenSafe (h₀) (level s N θ k))
local notation "entryOrder" => Board.order (window) (raise)




local instance spatialRestartHighSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialRestartHighBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

def TangentCeiling (d : Board s w N θ M) (p : ℕ) (X : TangentV) : Prop :=
  ∀ l ≤ s.grid.k, Capped ν₀ p (fun z => d.room.self_of_nhds.tangentJet l z
    (forward (r₀) w.2.1.2.1 X)) (Real.exp ((historyExponent m+10)*A)*‖forward (r₀) w.2.1.2.1 X‖)

/-- Uniform moments of the differentiated potential on the entire
probability space, including the samples outside the safe set. -/
structure ThermalReserve (d : Board s w N θ M) (p : ℕ) : Prop where
  retained : d.Retention
  jet : ∀ X, d.TangentCeiling p X
  response : ∀ (X : TangentV) {k : ℕ} (hk : k ≤ endIndex) (l : ℕ), l ≤ s.grid.k →
    Capped ν₀ p (d.U hk X l) (Real.exp ((historyExponent m+39)*A)*scaling w A (r₀) X)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem jet_price {p : ℕ} (hn : 0 < p) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hM : 103 < m.H) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input}
      {N θ M : ℝ} (d : Board s w N θ M), A/2 ≤ -w.1 → ‖w.2.1.2.1‖ ≤ 1 →
      ∀ X : TangentV, d.TangentCeiling p X := by
  have hh := amplification_nonneg m
  filter_upwards [Room.weight_high hn W φ m B,
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop basisCharge)] with A he hC
  intro s w N θ M d hl hg X l hℓ
  let v := forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X
  let a := d.room.self_of_nhds
  have ha := he a d.room hl
  have h₁ : ∀ᵐ z ∂ν₀, ‖a.tangentJet l z v‖ ≤
      basisCharge * (1+amplification m)^s.grid.k * ‖v‖ * ‖a.firstWeight z‖ := by
    refine .of_forall fun z => ?_
    rw [Real.norm_of_nonneg (a.firstWeight_nn z)]
    exact a.capped_tangent hℓ hg hM z v
  have hc := basisCharge_nn
  refine (ha.capped.weighted (by positivity) h₁).mono ?_
  have h₂ : (1+amplification m)^s.grid.k ≤ Real.exp (q.setup.loss.K*A*amplification m) := by
    refine (pow_le_pow_left₀ (by positivity)
      ((add_comm _ _).le.trans (Real.add_one_le_exp _)) s.grid.k).trans ?_
    rw [←Real.exp_nat_mul,Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right s.grid.count hh
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul hC h₂ (by positivity) (Real.exp_pos _).le) (norm_nonneg v)) (Real.exp_pos _).le).trans_eq ?_
  rw [mul_right_comm _ ‖v‖,←Real.exp_add,←Real.exp_add]
  unfold v historyExponent
  ring_nf


theorem reserve_even {p : ℕ} (hn : 0 < p)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hM : 103 < m.H) :
    ∀ᶠ N in atTop, ∀ {A θ M : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M), A/2 ≤ -w.1 → ‖w.2.1.2.1‖ ≤ 1 → d.ThermalReserve (2*p) := by
  obtain ⟨T,hT⟩ := eventually_atTop.1 <| (jet_price (Nat.mul_pos (by decide : 0<2) hn)
    W φ m B hM).and ((annularGain_large p).and (Room.coord_small (W:=W) (B:=B) φ m))
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (4*φ.radius),retention W φ m B hM]
    with N ht hφ hr
  intro A θ M s w d hl hw
  obtain ⟨hj,hg,hc⟩ := hT A (ht.trans d.fit.low)
  have heps : d.room.self_of_nhds.data.i.ε * φ.radius < 1 / 2 := by
    let r := d.room.self_of_nhds
    have hu : r.data.i.ε = Real.exp (-(-w.1)) := record_scale r.pos w.2.1
    rw [hu,Real.exp_neg,inv_mul_lt_iff₀ (Real.exp_pos _)]
    linarith only [d.fit.low,hφ,hl,Real.add_one_le_exp (-w.1)]
  refine ⟨hr d hl hw,hj d hl hw,?_⟩
  intro X k hk l hℓ
  exact d.response_ceiling hn.ne' hk X (hc _ heps _) hg l hℓ

theorem current_reserve {p : ℕ} (hn : p ≠ 0) (hj : j ≤ endIndex) (hk : k ≤ endIndex) (X : TangentV) {D E : ℝ}
    (ht : Even.Capped ν₀ p (fun z => (h₀).tangentJet (level s N θ j) z
      (forward (r₀) w.2.1.2.1 X)) D)
    (hu : Even.Capped ν₀ p (d.U hk X (level s N θ j)) E) :
    Even.Capped ν₀ p (d.current hj hk X)
      ((4/β^2 / (d.site hj).S)*(kineticCost s*‖forward (r₀) w.2.1.2.1 X‖+(D+E))) := by
  let v := forward (r₀) w.2.1.2.1 X
  have hv : ‖kinetic v.2.1‖ ≤ ‖v‖ := (norm_snd_le v.2.1.2).trans
    ((norm_snd_le v.2.1).trans ((norm_fst_le v.2).trans (norm_snd_le v)))
  let p₀ := s.scheduled d.fit d.small hj
  have hs : (d.site hj).S ≤ 1 :=
    under ((d.radius_upper hj).trans (by linarith only [s.pos]))
  have hp := (d.site hj).positive
  refine (ht.sub hu hn).affine hn
    (mul_nonneg (kineticCost_nn s) (norm_nonneg _)) (by positivity) ?_
  refine .of_forall fun z => ?_
  rw [d.current_eq hj hk X z]
  refine (Reading.sandwich_budget (d.site hj) z hs
    ((h₀).bounded p₀.bound (restore W z)) v.2.1 (d.force hj hk X z)).trans ?_
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hv (kineticCost_nn s)) le_rfl) (by positivity)


end Board
end Gauge
end Critical.Shield.Method.Vary
