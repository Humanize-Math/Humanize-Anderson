import Critical.SpatialRestartWide
import Critical.TangentThermalPrechoice
import Critical.TangentThermalPrestride
import Critical.AnnulusFrozenSpan
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialRestartShiftFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




local instance spatialRestartShiftSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialRestartShiftBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

local notation "zone" => Room.safe (h₀) (level s N θ k)
local notation "raw" => Real.exp ((historyExponent m+41)*A)
local notation "sample" => (ℕ → Ω)


local instance spatialRestartShiftVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "torus" => (volume : Measure UnitTorus)
local notation "pairVol" => (Measure.prod (torus) (torus))


open Shot.Thermal
local notation "UV" => UnitTorusL2

local notation "ind" => level s N θ
variable {r : ℕ}
local notation "lag" => slotLag θ n r

include d in
omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem restart_front (hk : k ≤ endIndex) :
    s.grid.t (ind k) ≤ rad k^2 ∧ s.grid.t (ind k+1) ≤ 2*rad k^2 := by
  let p := s.scheduled d.fit d.small hk
  have hh := (s.grid.onArc p.bound p.arc).before
  change s.grid.t (ind k) ≤ RealAxis.HeatSymbol.time (-Real.log (rad k)) at hh
  rw [RealAxis.HeatSymbol.time,neg_neg,Real.exp_log (d.fit.pos hk)] at hh
  exact ⟨hh,(s.grid.step _ (d.restart_level_open hk)).2.trans
    (mul_le_mul (by linarith only [q.setup.step,q.setup.small]) hh
      (s.grid.pos _).le (by norm_num))⟩

/-- The selected empty interval begins at the physical boundary.
Its first mesh face above quadruple time is still before the target. -/
structure Clearing (hk : k ≤ endIndex) (hi : i ≤ k) where
  cut : ℕ
  old : ind i < cut
  recent : cut < ind k
  time : 4*(d.site (hi.trans hk)).S ≤ s.grid.t (cut+1)
  upper : s.grid.t (cut+1) ≤ 8*(d.site (hi.trans hk)).S

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem clearing (g : Regime C N θ) {hk : k ≤ endIndex} (hi : i < k) :
    Nonempty (d.Clearing hk hi.le) := by
  classical
  have hi' := hi.le.trans hk
  have ht := d.restart_level_open hk
  have hs : 16*rad i ≤ rad k :=
    ((le_div_iff₀ (d.fit.pos hi')).mp (g.bounds d.fit (hi.trans_le hk)).1).trans
      (d.fit.site_le g hi hk)
  have he : 8*rad i^2 < rad k^2 := by
    have hu := d.fit.pos hi'
    nlinarith only [sq_pos_of_pos hu,pow_le_pow_left₀ (show 0 ≤ 16*rad i by positivity) hs 2]
  have hw : rad k^2 ≤ s.grid.t (ind k+1) :=
    d.level_square hk le_rfl ht
  have hv : ∃ l : ℕ, 4*rad i^2 ≤ s.grid.t (l+1) :=
    ⟨ind k,by linarith only [he,hw,sq_nonneg (rad i)]⟩
  let c := Nat.find hv
  have hc : c ≤ ind k := Nat.find_min' hv (by linarith only [he,hw,sq_nonneg (rad i)])
  have h₀' : 4*rad i^2 ≤ s.grid.t (c+1) := Nat.find_spec hv
  have ho : ind i < c := by
    by_contra! h
    have hu := (s.grid.increasing (Nat.succ_le_succ h) (d.restart_level_open hi')).trans
      (d.restart_front hi').2
    linarith only [hu,h₀',sq_pos_of_pos (d.fit.pos hi')]
  have hpre : s.grid.t c < 4*rad i^2 := by
    have hv' : ¬4*rad i^2 ≤ s.grid.t (c-1+1) := Nat.find_min hv (show c-1 < c by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ c)] at hv'
    exact lt_of_not_ge hv'
  have hu : s.grid.t (c+1) ≤ 8*rad i^2 := by
    refine (s.grid.step c (hc.trans_lt ht)).2.trans ?_
    have h' := mul_le_mul_of_nonneg_right
      (show 1+q.setup.g ≤ 2 by linarith only [q.setup.step,q.setup.small]) (s.grid.pos c).le
    linarith only [h',hpre]
  have hr : c < ind k := by
    apply lt_of_le_of_ne hc
    intro heq
    rw [heq] at hu
    exact (not_lt_of_ge (hw.trans hu)) he
  refine ⟨c,ho,hr,?_,?_⟩
  · rw [d.site_time]
    exact h₀'
  · rw [d.site_time]
    exact hu

variable {d} in
omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem Clearing.open_cut {hk : k ≤ endIndex} {hi : i ≤ k}
    (b : d.Clearing hk hi) : b.cut < s.grid.k :=
  b.recent.trans (d.restart_level_open hk)

end Board
end Gauge
end Critical.Shield.Method.Vary
