import Critical.SpatialRestartGuarded

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialRestartMenuFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




local instance spatialRestartMenuSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialRestartMenuBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

variable {S : Set (PT)} {p : ℕ}

theorem mixed_field_cap (hr : d.ThermalReserve 256)
    (hk : k ≤ endIndex) (hi : i ≤ k) (X : TangentV) (t : PT) :
    Capped ((ν₀).restrict E) 256 (fun z => d.oldSize hk hi X z t)
      (Real.exp ((historyExponent m+41)*A)) := by
  obtain ⟨Y,hY,hy⟩ := d.mixed_envelope hr (by decide) hk hi X
  have hs : 0 < scaling w A (r₀) X := Shot.factor_pos A (r₀) w.2.1.2.1 X
  refine ⟨_,hY.norm.mono_measure Measure.restrict_le_self,ae_mono Measure.restrict_le_self ?_⟩
  filter_upwards [hy] with z hz
  change ‖‖_‖ / scaling w A (r₀) X‖ ≤ ‖Y z‖
  rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) hs.le),div_le_iff₀ hs,mul_comm]
  exact hz t

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem test_cube_meas (r ℓ : ℝ) (x : UnitTorus) : MeasurableSet (Shot.cube r ℓ x) :=
  (measurableSet_lt (measurable_fst.dist measurable_const) measurable_const).inter
    (measurableSet_le (measurable_fst.dist measurable_snd) measurable_const)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem estimate_sum {Y : Fin (k+1) → (ℕ → Ω) → (PT) → ℝ}
    (hp : p ≠ 0) (h : ∀ i, Shot.JointEstimate ν₀ p (Y i) H) (hH : (k+1:ℝ)*H ≤ b) :
    Shot.JointEstimate ν₀ p (fun z t => ∑ i, Y i z t) b where
  joint ν hν := by
    exact Finset.aestronglyMeasurable_sum (f:=fun i => Function.uncurry (Y i))
      Finset.univ fun i _ => (h i).joint _ hν
  point t := by
    refine (Bound.uniform_sum (T:=fun i z => Y i z t) hp Finset.univ
      (fun i _ => (h i).point t)).mono ?_
    simpa only [Finset.card_univ,Fintype.card_fin,Nat.cast_add,Nat.cast_one] using hH

def menu (hk : k ≤ endIndex) (X : TangentV) (E : Fin (k+1) → Set (ℕ → Ω))
    (S : Set (PT)) (z : ℕ → Ω) (t : PT) :=
  ∑ e : Fin (k+1), d.guarded hk (Nat.le_of_lt_succ e.isLt) X (E e) S z t

theorem menu_dom (hk : k ≤ endIndex) (X : TangentV) (E : Fin (k+1) → Set (ℕ → Ω))
    {z : ℕ → Ω} {t : PT} (e : Fin (k+1)) (he : z ∈ E e) (ht : t ∈ S) :
    d.oldSize hk (Nat.le_of_lt_succ e.isLt) X z t ≤ ‖d.menu hk X E S z t‖ := by
  refine le_trans ?_ (Real.le_norm_self _)
  let Y (i : Fin (k+1)) := d.guarded hk (Nat.le_of_lt_succ i.isLt) X (E i) S z t
  refine le_trans (b:=Y e) ?_ (Finset.single_le_sum (f:=Y)
    (fun i _ => d.guarded_nonneg _ _ _ _ _ _ _) (Finset.mem_univ _))
  unfold Y guarded
  rw [Set.indicator_of_mem (show (z,t) ∈ (E e) ×ˢ S from ⟨he,ht⟩)]
  exact le_rfl

theorem menu_joint (hk : k ≤ endIndex) (X : TangentV) (E : Fin (k+1) → Set (ℕ → Ω))
    (he : ∀ i, MeasurableSet (E i))
    (hs : ∀ i, E i ⊆ (h₀).safe (level s N θ k))
    (hS : MeasurableSet S) (hp : p ≠ 0)
    (hH : 0 ≤ H) (hh : (k+1:ℝ)*H ≤ b)
    (hc : ∀ i : Fin (k+1), ∀ t ∈ S, Capped ((ν₀).restrict (E i)) p
      (fun z => d.oldSize hk (Nat.le_of_lt_succ i.isLt) X z t) H) :
    Shot.JointEstimate ν₀ p (d.menu hk X E S) b :=
  estimate_sum (Y:=fun i => d.guarded hk (Nat.le_of_lt_succ i.isLt) X (E i) S)
    hp (fun i => d.guarded_joint _ _ X (he i) (hs i) hS hH (hc i)) hh


end Board
end Gauge
end Critical.Shield.Method.Vary
