import Critical.SpatialRestartShift
import Critical.TangentSlotPulseNarrow
import Critical.SpatialRestartPhysical
import Critical.TangentThermalPrestride
import Critical.AnnulusFrozenSpan
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialRestartSupportFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000
set_option Elab.async false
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

variable {i l n f o : ℕ} {η ε D κ c : ℝ}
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




local instance spatialRestartSupportSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialRestartSupportBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

local notation "zone" => Room.safe (h₀) (level s N θ k)
local notation "raw" => Real.exp ((historyExponent m+41)*A)
local notation "sample" => (ℕ → Ω)


local instance spatialRestartSupportVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "torus" => (volume : Measure UnitTorus)
local notation "pairVol" => (Measure.prod (torus) (torus))


open Shot.Thermal
local notation "UV" => UnitTorusL2

local notation "ind" => level s N θ
variable {r : ℕ}
local notation "lag" => slotLag θ n r

local notation "Rk" => A^2*rad k
variable {d}

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem Clearing.early {hk : k ≤ endIndex} {hi : i ≤ k} {x : UnitTorus} {z : ℕ → Ω}
    (b : d.Clearing hk hi) (hv : d.DeepVacant hk hi z x)
    {g : ℕ} (hg : g ∈ Finset.Ico (ind i) (ind k))
    (ht : s.grid.t (g+1) < A*s.grid.t (b.cut+1))
    (y : UnitTorus) (hy : dist y x ≤ 300*(Rk)) :
    (h₀).mask g z y = 0 := by
  have hh : A ≤ (⌊A⌋₊:ℝ)+1 := (Nat.lt_floor_add_one A).le
  have ha : 8*A ≤ (⌊A⌋₊:ℝ)^2 := by
    nlinarith only [hh,s.large,sq_nonneg ((⌊A⌋₊:ℝ)-16)]
  refine hv g hg ((div_lt_iff₀' (sq_pos_of_pos s.rolling_good.2.1.1)).mpr ?_) y ?_
  · have hu := mul_le_mul_of_nonneg_left b.upper s.pos.le
    have hl := mul_le_mul_of_nonneg_right ha (d.site (hi.trans hk)).positive.le
    linarith only [hu,hl,ht]
  · linarith only [hy,mul_nonneg (sq_nonneg A) (d.fit.pos hk).le,
      Real.sqrt_nonneg (s.grid.t (g+1))]

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem Clearing.strict {hk : k ≤ endIndex} {hi : i ≤ k} 
    (b : d.Clearing hk hi) {g : ℕ}
    (ht : A*s.grid.t (b.cut+1) ≤ s.grid.t (g+1)) : b.cut < g := by
  by_contra! h
  have hu := s.grid.increasing (Nat.succ_le_succ h) b.open_cut
  exact not_lt_of_ge (ht.trans hu)
    (lt_mul_of_one_lt_left (s.grid.pos _) (by linarith only [s.large]))

include d in
omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem front_radius (hk : k ≤ endIndex) {g : ℕ} (hg : g < ind k) :
    Real.sqrt (s.grid.t (g+1)) ≤ rad k := by
  refine Real.sqrt_le_iff.mpr ⟨(d.fit.pos hk).le,?_⟩
  exact (s.grid.increasing hg (d.restart_level_open hk).le).trans (d.restart_front hk).1

theorem Clearing.inner {hk : k ≤ endIndex} {hi : i ≤ k} {x : UnitTorus} {z : ℕ → Ω}
    (b : d.Clearing hk hi) (hs : d.DecisionSignals)
    (hv : d.DeepVacant hk hi z x)
    {g : ℕ} (hg : g < ind k) {y : UnitTorus} (hy : dist y x ≤ 8*(Rk)) :
    (h₀).FrozenVacant z y (A^2*Real.sqrt (s.grid.t (g+1))) (s.grid.t (b.cut+1)/8)
      b.cut g := by
  intro t ht ht' u hu
  obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp ht
  rw [← hs.mask ((h₂.trans hg).trans (d.restart_level_open hk))]
  refine hv t (Finset.mem_Ico.mpr ⟨b.old.le.trans h₁,h₂.trans hg⟩)
    (by linarith only [ht',b.upper]) u ?_
  have hτ := mul_le_mul_of_nonneg_left (front_radius (d:=d) hk hg) (sq_nonneg A)
  linarith only [dist_triangle u y x,hy,hτ,hu,mul_nonneg (sq_nonneg A) (d.fit.pos hk).le]

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem Clearing.cool {hk : k ≤ endIndex} {hi : i ≤ k} {x : UnitTorus} {z : ℕ → Ω}
    (b : d.Clearing hk hi) (hv : d.DeepVacant hk hi z x)
    {p : UnitTorus} (hp : dist p x ≤ 256*(Rk)) :
    (h₀).Vacant z p (A^2*Real.sqrt (s.grid.t (b.cut+1)))
      (2*((d.site (hi.trans hk)).S/16)) (ind i) b.cut := by
  intro t ht ht' u hu
  obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp ht
  refine hv t (Finset.mem_Ico.mpr ⟨h₁,h₂.trans b.recent⟩)
    (by linarith only [ht',(d.site (hi.trans hk)).positive]) u ?_
  have hτ := mul_le_mul_of_nonneg_left (front_radius (d:=d) hk b.recent) (sq_nonneg A)
  linarith only [dist_triangle u p x,hp,hτ,hu,mul_nonneg (sq_nonneg A) (d.fit.pos hk).le]

end Board
end Gauge
end Critical.Shield.Method.Vary
