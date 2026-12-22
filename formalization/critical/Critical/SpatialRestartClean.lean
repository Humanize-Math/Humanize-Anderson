import Critical.SpatialRestartSignal

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialRestartCleanFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




local instance spatialRestartCleanSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialRestartCleanBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

local notation "π₀" => coord (endLevel+1)
local notation "rslot" => level s N θ k

theorem depth_price (m : Method q.setup) (K : ℝ) :
    256*(historyExponent m+63) + 2 ≤ 5*(plateDepth (frozenExponent q m.H K)).val := by
  have he : 256*(frozenExponent q m.H K+12) ≤
      (plateDepth (frozenExponent q m.H K)).val := le_max_right _ _
  have hh : historyExponent m + 61 ≤ frozenExponent q m.H K := by
    rw [frozenExponent_eq]
    linarith only [mul_nonneg (allGain_nn m K) q.setup.loss.pos.le, historyExponent_nonneg m]
  linarith only [hh,he,historyExponent_nonneg m]

omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem triple_cost (s : Gauge W φ m B A)
    (ht : 256*(historyExponent m+63)+2 ≤ 5*(plateDepth (frozenExponent q m.H K)).val)
    {X Y Z : Set (ℕ → Ω)}
    (hx : (ν₀).real X ≤ Real.exp (-(8*(plateDepth (frozenExponent q m.H K)).val)*A))
    (hy : (ν₀).real Y ≤ Real.exp (-(5*(plateDepth (frozenExponent q m.H K)).val)*A))
    (hz : (ν₀).real Z ≤ Real.exp (-(restartPrice m K+2)*A)) :
    (ν₀).real (X ∪ Y ∪ Z) ≤ Real.exp (-256*((historyExponent m+63)*A)) := by
  let c := 256*(historyExponent m+63)
  have hc : c+2 ≤ restartPrice m K+2 := by unfold c; linarith only [restartPrice_lower m K]
  have ha := s.pos
  have hdep : 1 ≤ (plateDepth (frozenExponent q m.H K)).val := le_max_left _ _
  have hx' := hx.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (by unfold c; linarith only [ht,hdep] : -(8*(plateDepth (frozenExponent q m.H K)).val) ≤ -(c+2)) ha.le))
  have hy' := hy.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg ht) ha.le))
  have hz' := hz.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hc) ha.le))
  refine (measureReal_union_le _ _).trans ((add_le_add
    ((measureReal_union_le _ _).trans (add_le_add hx' hy')) hz').trans ?_)
  have h₃ : 3 ≤ Real.exp (2*A) :=
    le_trans (by linarith only [s.large]) (Real.add_one_le_exp _)
  have he := mul_le_mul_of_nonneg_right h₃ (Real.exp_pos (-(c+2)*A)).le
  rw [←Real.exp_add,show 2*A+ -(c+2)*A = -256*((historyExponent m+63)*A)
    by unfold c;ring] at he
  change _ ≤ Real.exp (-256*((historyExponent m+63)*A))
  dsimp only [c] at he
  linarith only [he]

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem energy_clean (hk : k ≤ endIndex) (ha : SensorIdentity W φ m B)
    (hL : (ν₀).real ((h₀).safe (rslot))ᶜ ≤ Real.exp (-(restartPrice m K+2)*A))
    {F : Set (ℕ → Ω)} (hF : MeasurableSet F)
    (hf : (ν₀).real F ≤ Real.exp (-(5*(plateDepth (frozenExponent q m.H K)).val)*A))
    (hv : ∀ᵐ z ∂ν₀, z ∉ F → z ∈ (h₀).frozenSafe (rslot) →
      (h₀).EnergyBound (π₀) (rslot) g z)
    (hE : MeasurableSet E) (he : (ν₀).real E ≤ Real.exp (-(8*(plateDepth (frozenExponent q m.H K)).val)*A))
    (ht : ∀ z ∉ E, HeatCharge (d.site hk) z s.startTime A g probeConstant) :
    d.NoiseAgrees k ∧ d.EnergyRow hk g := by
  have hl := (s.scheduled d.fit d.small hk).bound
  obtain ⟨_,hs,hn⟩ := ha (h₀) hl
  have hp := depth_price m K
  refine ⟨hn,E ∪ F ∪ ((h₀).safe (rslot))ᶜ,(hE.union hF).union ((h₀).safe_meas hl).compl,
    triple_cost s hp he hf hL,?_⟩
  filter_upwards [hv] with z hz
  intro hi
  have hc : z ∈ (h₀).frozenSafe (rslot) := hs.symm ▸ Classical.byContradiction
    (fun hm : z ∉ (h₀).safe (rslot) => hi (Or.inr hm))
  exact ⟨(h₀).frozenSafe_good hc,hz (fun hm => hi (Or.inl (Or.inr hm))) hc,
    ht z (fun hm => hi (Or.inl (Or.inl hm)))⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
