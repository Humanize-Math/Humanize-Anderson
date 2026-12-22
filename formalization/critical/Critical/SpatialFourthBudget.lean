import Critical.SpatialFourthCrude

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialFourthBudgetFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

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

namespace Room

variable (h : s.Room w)
local instance spatialFourthBudgetSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialFourthBudgetBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {π : ℕ → H →L[ℝ] RealTorusL2} {θ : ℕ → ℝ} {a : ℕ → ℕ → Ω} {z : ℕ → Ω}
  {D : Operator} {d : H}


variable {h} (l : h.FrozenLeg j z θ a D) (hj : j < s.grid.k)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small

set_option Elab.async false
open Shot Spatial.Gate
variable {U V C F S : ℝ} {k i J : ℕ}

structure PlaneCost (h : s.Room w) (π : ℕ → H →L[ℝ] RealTorusL2) (K U V S : ℝ) : Prop where
  probes : RateProbes s K
  one : 1 ≤ (⌊A⌋₊:ℝ)
  nonneg : 0 ≤ U ∧ 0 ≤ V ∧ 0 ≤ S
  strength : |w.2.1.2.1| ≤ 8
  delay : 1/s.startTime ≤ S
  unit : ∀ i, ‖π i‖ ≤ 1
  lift : ∀ i ≤ s.grid.k, ∀ l, ‖(h.channels i l).lift‖ ≤ U
  drift : ∀ i ≤ s.grid.k, (motionBudget s:ℝ)*‖h.combined π i‖ ≤ V

def initialPrice (s : Gauge W φ m B A) (C U S F : ℝ) :=
  seedFactor s C * 8 + 2*responseGain m*(8*U*F)*S + jitterRate

def markPrice (m : Method q.setup) (K U V S F : ℝ) :=
  2*responseGain m*(q.setup.M*motionFactor m K V U*F)*S

namespace PlaneCost
variable (c : h.PlaneCost π K U V S)
include c

theorem unit_le (i : ℕ) (hd : ‖d‖ ≤ 1) : ‖π i d‖ ≤ 1 :=
  ((π i).le_opNorm d).trans ((mul_le_of_le_one_left (norm_nonneg _) (c.unit i)).trans hd)

theorem bare_size (hd : ‖d‖ ≤ 1) :
    Spatial.Gate.energy (h.seedSheet π d) ≤ 8 ∧ ‖h.seedSheet π d‖ ≤ 8*U := by
  constructor
  · exact (h.seedSheet_energy π d).trans
      ((mul_le_of_le_one_right (abs_nonneg _) (c.unit_le 0 hd)).trans c.strength)
  · exact (h.seedSheet_norm π d).trans
      ((mul_le_of_le_one_right (by positivity) (c.unit_le 0 hd)).trans
        (mul_le_mul c.strength (c.lift 0 (Nat.zero_le _) 0)
          (norm_nonneg (h.channels 0 0).lift) (by norm_num)))

theorem init_cost (hd : ‖d‖ ≤ 1)
    (hz : h.frozenNoise π 0 z d = perturbing (h.seedSheet π d))
    {hj : j < s.grid.k} (p : h.Panel hj z M C F) :
    Spatial.Gate.energy (h.incoming π z d j)/τ ≤ initialPrice s C U S F := by
  have ht := s.grid.pos (j+1)
  have he := (one_div_le_one_div_of_le s.startTime_pos (s.grid.first _ hj)).trans c.delay
  have hg := responseGain_nonneg m
  have hf := p.nonneg
  have hh := jitter_nonneg
  have hu := c.nonneg.1
  obtain ⟨hb,hn⟩ := c.bare_size hd
  unfold incoming initialPrice
  rw [hz,← restricted_all]
  refine (div_le_div_of_nonneg_right (restricted_add _ _ _) ht.le).trans ?_
  rw [restricted_all,restricted_all,add_div]
  refine add_le_add ((p.initial_block c.probes _).trans (add_le_add
    (mul_le_mul_of_nonneg_left hb (by unfold seedFactor; positivity)) ?_)) ?_
  · rw [div_eq_mul_one_div]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn hf)
      (by positivity)) he (by positivity) (by positivity)
  · exact (h.jitter_energy (j:=j) π z d).trans
      ((mul_le_of_le_one_right (by positivity) (c.unit_le _ hd)).trans
        (mul_le_of_le_one_right hh (inv_le_one_of_one_le₀ c.one)))

theorem size (hi : i < s.grid.k) (hd : ‖d‖ ≤ 1) (z : ℕ → Ω) :
    priceAt s i * ‖h.incidence π i z d‖ ≤ q.setup.M * motionFactor m K V U := by
  have hσ := s.grid.pos (i+1)
  obtain ⟨hu,hv,_⟩ := c.nonneg
  have hm := motionFactor_nn m K hv hu
  have hn := q.setup.nonneg
  have h' := (h.incidence_norm π hi z d (c.lift _ hi _) (c.unit _) c.one c.probes
    (c.drift _ hi.le)).trans (mul_le_of_le_one_right (by positivity) hd)
  refine (mul_le_mul_of_nonneg_left h' (div_nonneg hn hσ.le)).trans_eq ?_
  field_simp
  ring

theorem mark_cost (hi : i < j) (hj : j < s.grid.k) (hd : ‖d‖ ≤ 1) (hf : 0 ≤ F) :
    remainderCost s F i j (h.incidence π i z d) ≤ markPrice m K U V S F := by
  have he := (one_div_le_one_div_of_le s.startTime_pos (s.grid.first _ hj)).trans c.delay
  have hg := responseGain_nonneg m
  have hn := q.setup.nonneg
  have hp : 0 ≤ priceAt s i := div_nonneg hn (s.grid.pos (i+1)).le
  have hm := motionFactor_nn m K c.nonneg.2.1 c.nonneg.1
  unfold remainderCost markPrice
  rw [div_eq_mul_one_div]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (c.size (hi.trans hj) hd z) hf) (by positivity)) he
    (one_div_nonneg.mpr (s.grid.pos _).le) (by positivity)

end PlaneCost

end Room
end Gauge
end Critical.Shield.Method.Vary
