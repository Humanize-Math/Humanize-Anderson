import Critical.SpatialRestartMenu

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialRestartMatchedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




local instance spatialRestartMatchedSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialRestartMatchedBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

local notation "ε₀" => Real.exp (-22*A)
local notation "sample" => (ℕ → Ω)

def mixedEntry (hk : k ≤ endIndex) (hi : i ≤ k) (X : TangentV) (z : ℕ → Ω) (t : PT) :=
  Reading.report (d.site hk).positive (d.current hk (hi.trans hk) X z) t

/-- Conditions for an admissible common silent interval.
The estimates in the first component are required only on the indicated
events, whereas the comparison itself is tested on two coupled samples. -/
structure MatchedCell (hk : k ≤ endIndex) (X : TangentV) (lo : ℕ)
    (x : UnitTorus) (ρ c : ℝ) where
  good : Fin (k+1) → Set (sample)
  measurable_good : ∀ i, MeasurableSet (good i)
  safe : ∀ i, good i ⊆ (h₀).safe (level s N θ k)
  price_good : ∀ (i : Fin (k+1)), ∀ p ∈ Shot.cube (rad k) (M*Real.log N) x,
    Capped ((ν₀).restrict (good i)) 128 (fun z =>
      d.mixedEntry hk (Nat.le_of_lt_succ i.isLt) X z p) (scaling w A (r₀) X*c)
  Z : (sample) × (sample) → ℝ
  bad : Set ((sample) × (sample))
  measurable : MeasurableSet bad
  price : (twins W (Metric.closedBall x ρ)).real bad ≤
    Real.exp (-256*((historyExponent m+63)*A))
  error : Bound (twins W (Metric.closedBall x ρ)) 128 Z (ε₀)
  matched : ∀ᵐ z ∂twins W (Metric.closedBall x ρ), z ∉ bad →
    ∃ i : Fin (k+1), lo ≤ i.val ∧ z.2 ∈ good i ∧
      ∀ᵐ p ∂volume.restrict (Shot.cube (rad k) (M*Real.log N) x),
        ‖d.mixedEntry hk (Nat.le_of_lt_succ i.isLt) X z.1 p -
          d.mixedEntry hk (Nat.le_of_lt_succ i.isLt) X z.2 p‖ ≤
            scaling w A (r₀) X * ‖Z z‖

theorem standardize_old {hk : k ≤ endIndex} {hi : i ≤ k} {t : PT} {p : ℕ}
    (h : Capped ((ν₀).restrict E) p (fun z =>
      d.mixedEntry hk hi X z t) ((σ₀)*c)) :
    Capped ((ν₀).restrict E) p (fun z => d.oldSize hk hi X z t) c := by
  have hs : 0 < (σ₀) := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have he : (σ₀)⁻¹*((σ₀)*c) ≤ c := le_of_eq (inv_mul_cancel_left₀ hs.ne' _)
  refine (h.weighted (inv_nonneg.mpr hs.le) (.of_forall fun z => ?_)).mono he
  change ‖‖d.mixedEntry hk hi X z t‖ / (σ₀)‖ ≤ _
  exact le_of_eq (by rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) hs.le),div_eq_inv_mul])

set_option Elab.async false in
theorem matched_entry {hk : k ≤ endIndex} {x : UnitTorus}
    (h : d.MatchedCell hk X lo x ρ c) (hr : d.ThermalReserve 256)
    (hc : 0 ≤ c) (h₁ : (k+1:ℝ)*c ≤ a₁)
    (h₂ : (k+1:ℝ)*Real.exp ((historyExponent m+41)*A) ≤ a₂) :
    Nonempty (d.RegularCell hk X lo x ρ a₁ a₂) := by
  let S := Shot.cube (rad k) (M*Real.log N) x
  have hS : MeasurableSet S := test_cube_meas _ _ _
  refine ⟨⟨d.menu hk X h.good S,h.Z,h.bad,h.measurable,h.price,
    d.menu_joint _ _ _ h.measurable_good h.safe hS (by decide) hc h₁
      (fun i t ht => d.standardize_old (h.price_good i t ht)),
    d.menu_joint _ _ _ h.measurable_good h.safe hS (by decide) (Real.exp_pos _).le h₂
      (fun i t _ => d.mixed_field_cap hr hk (Nat.le_of_lt_succ i.isLt) X t),h.error,?_⟩⟩
  have hs : 0 < (σ₀) := Shot.factor_pos A (r₀) w.2.1.2.1 X
  filter_upwards [h.matched] with z hz
  intro he
  obtain ⟨i,hi,hg,ht⟩ := hz he
  let hi' := Nat.le_of_lt_succ i.isLt
  refine ⟨i.val,hi,hi',?_⟩
  filter_upwards [ht,ae_restrict_mem hS] with t hp hm
  have hh := d.menu_dom hk X h.good i hg hm
  rw [←d.old_report hk hi',mul_add]
  let a := d.mixedEntry hk hi' X z.1 t
  let b := d.mixedEntry hk hi' X z.2 t
  change ‖a‖ ≤ _
  have hnorm := norm_add_le (a-b) b
  rw [sub_add_cancel] at hnorm
  refine hnorm.trans ?_
  rw [add_comm ((σ₀)*‖d.menu hk X h.good S z.2 t‖)]
  exact add_le_add hp (by simpa only [mul_comm (σ₀)] using (div_le_iff₀ hs).mp hh)


end Board
end Gauge
end Critical.Shield.Method.Vary
