import Critical.SpatialRestartSpread

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialRestartAggregateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




local instance spatialRestartAggregateSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialRestartAggregateBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

variable {r : ℕ}

theorem slotted_spread {hk : k ≤ endIndex} {x : UnitTorus}
    {Γ : Type} [MeasurableSpace Γ] (π : ProbabilityMeasure Γ)
    {Y : Γ → (ℕ → Ω) → ℝ} (h : Slotted W ρ a₁ a₂ (Real.exp (-22*A)) Y)
    (hm : MeasurableSet E)
    (he : (ν₀).real E ≤ Real.exp (-256*((historyExponent m+63)*A)))
    (hs : ∀ᵐ z ∂ν₀, z ∉ E → ∃ i, lo ≤ i ∧ ∃ hi : i ≤ k,
      ∀ p ∈ Shot.cube (rad k) (M*Real.log N) x,
        ‖d.oldPulse hk hi X z p - d.oldDifference hk hi X z p‖ ≤
          scaling w A (r₀) X * (∫ t, ‖Y t z‖ ∂(π : Measure Γ))) :
    Nonempty (d.SpreadCell hk X lo x ρ a₁ a₂) := by
  let L z := ∫ t, ‖Y t z‖ ∂(π : Measure Γ)
  have hn (z) : ‖L z‖ = L z := Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))
  obtain ⟨F,Q,hF,hQ,hf⟩ := h.distributed π (Real.exp_pos (-22*A)).le
  refine ⟨⟨L,⟨F,Q,hF,hQ,?_⟩,E,hm,he,?_⟩⟩
  · exact hf.mono fun z hz => (hn z).le.trans hz
  filter_upwards [hs] with z hz
  rw [hn z]
  exact hz


def SpreadHistory (j l r : ℕ) (u H : ℝ) (X : TangentV) :=
  ∀ k, j-depth θ ≤ k → k ≤ j → ∀ hk : k < endIndex, ∀ x : UnitTorus,
    Nonempty (d.SpreadCell hk.le X (j-r) x (sensorRadius s l)
      (A^r*H/scaling w A (r₀) X) (Real.exp ((u-17)*A)))

private theorem response_powers {a : ℝ} (ha : 1 ≤ a) (b : ℝ) :
    Real.exp a * Real.exp ((b-17)*a) ≤ Real.exp ((b-15)*a)/2 ∧
    Real.exp a * (Real.exp (-22*a)+Real.exp (-22*a)) ≤ Real.exp (-16*a)/2 := by
  have he : 2 ≤ Real.exp a := by linarith only [ha,Real.add_one_le_exp a]
  constructor
  · rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    refine (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq ?_
    rw [←Real.exp_add,←Real.exp_add]
    ring_nf
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),←two_mul]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le) (Real.exp_pos _).le)
    he (by norm_num) (by positivity)).trans ?_
  rw [←Real.exp_add,←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
  linarith only [ha]

theorem spread_history (hr : d.ThermalReserve 256)
    (hC : (2*(|M*Real.log N|+1))^4 ≤ A^12) (hA : A^12 ≤ Real.exp A)
    (hd : depth θ ≤ r) (hh : 0 ≤ H) (h : d.SpreadHistory j l r u H X) :
    d.OldWindows j l (j-r) u (A^(r+13)*H/(σ₀)) X := by
  intro k hk hk' hke x
  obtain ⟨c⟩ := h k hk hk' hke x
  have he : 2 ≤ A := by linarith only [s.large]
  have hs : 0 < (σ₀) := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have ha := s.pos
  have ht := response_powers (by linarith only [he] : 1 ≤ A) u
  refine d.spread_witness c hr (by omega) ?_
    ((mul_le_mul_of_nonneg_right (hC.trans hA) (Real.exp_pos _).le).trans ht.1)
    ((mul_le_mul_of_nonneg_right (hC.trans hA) (by positivity)).trans ht.2)
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hC (by positivity)) he
    (by norm_num) (by positivity)).trans_eq ?_
  rw [pow_add]
  ring

theorem spread_coverage (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B M : ℝ) (hM : 103 < m.H) :
    ∀ᶠ N in atTop, ∀ {A θ : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M), A/2 ≤ -w.1 → ‖w.2.1.2.1‖ ≤ 1 →
      ∀ {r j l : ℕ} {u H : ℝ} {X : TangentV}, depth θ ≤ r → 0 ≤ H →
      d.SpreadHistory j l r u H X →
        d.OldWindows j l (j-r) u (A^(r+13)*H/scaling w A (Tangent.Radii.radius N A θ 0) X) X := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp <| (cube_price M).and
    (Reset.eventually_poly (show (0:ℝ)<1 by norm_num) 12 1)
  filter_upwards [eventually_ge_atTop T,reserve_even (by decide : 0<(128:ℕ)) W φ m B hM]
    with N hn hr
  intro A θ s w d hl hw
  obtain ⟨hC,hA⟩ := hT A (hn.trans d.fit.low)
  have hp : A^12 ≤ Real.exp A := by simpa only [mul_one,one_mul] using hA
  exact fun _ _ _ _ _ _ hd hh h =>
    d.spread_history (hr d hl hw) (hC d.fit).2.1 hp hd hh h


end Board
end Gauge
end Critical.Shield.Method.Vary
