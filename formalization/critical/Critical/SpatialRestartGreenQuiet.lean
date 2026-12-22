import Critical.SpatialRestartGreenTrial
import Critical.TangentThermalPrechoice
import Critical.TangentThermalPrestride
import Critical.AnnulusFrozenSpan
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialRestartGreenQuietFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




local instance spatialRestartGreenQuietSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialRestartGreenQuietBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

local notation "zone" => Room.safe (h₀) (level s N θ k)
local notation "raw" => Real.exp ((historyExponent m+41)*A)
local notation "sample" => (ℕ → Ω)


local instance spatialRestartGreenQuietVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "torus" => (volume : Measure UnitTorus)
local notation "pairVol" => (Measure.prod (torus) (torus))


open Shot.Thermal
local notation "UV" => UnitTorusL2

local notation "ind" => level s N θ
variable {r : ℕ}
local notation "lag" => slotLag θ n r

open Shot
omit [StandardBorelSpace Ω] [Nonempty Ω]

private theorem vanish_between (h : s.Room w) {z : ℕ → Ω} {x : UnitTorus}
    {i j : ℕ} (hij : i ≤ j) {v : UnitTorusDomain} (hv : Screen.Supported v (testing R x))
    (hθ : ∀ l ∈ Finset.Ico i j, s.grid.t (l+1)/(⌊A⌋₊:ℝ)^2 < ε)
    (hg : h.Vacant z x R ε i j) :
    (s.potentialAt j w z-s.potentialAt i w z) (v:UV) = 0 := by
  induction hij with
  | refl => simp
  | @step l hl ih =>
    have hh : Finset.Ico i l ⊆ Finset.Ico i (l+1) :=
      Finset.Ico_subset_Ico_right (Nat.le_succ _)
    have hu := ih (fun k hk => hθ k (hh hk)) (fun k hk => hg k (hh hk))
    have hj : l ∈ Finset.Ico i (l+1) := Finset.mem_Ico.mpr ⟨hl, Nat.lt_succ_self _⟩
    rw [h.evolve,add_sub_right_comm,ContinuousLinearMap.add_apply,hu,zero_add]
    exact quiet_insert s l (h.mask l z) hv (hg l hj (hθ l hj))

def greenVacant (hj : j < endIndex) (x : UnitTorus) : Set (ℕ → Ω) :=
  {z | (h₀).Vacant z x ((A/2)^2*Real.sqrt (d.site (j:=j+1) hj).S)
      (2*(d.site (j:=j+1) hj).S) (ind j) (ind (j+1))}

theorem greenVacant_meas (hj : j < endIndex) (x : UnitTorus) :
    MeasurableSet (d.greenVacant hj x) :=
  (h₀).vacant_meas _ _ _ _ _

set_option maxHeartbeats 85000 in
private theorem quiet_patch (hj : j < endIndex) (hr : Regime C N θ)
    {z : ℕ → Ω} {x : UnitTorus} (hv : z ∈ d.greenVacant hj x)
    {u : UnitTorusDomain}
    (hu : Screen.Supported u (testing ((A/2)^2*Real.sqrt (d.site (j:=j+1) hj).S) x)) :
    ((d.site (j:=j+1) hj).b.V z - (d.site hj.le).b.V z) (u:UV) = 0 := by
  change ((Room.stage (h₀) (ind (j+1))).V (restore W z) -
    (Room.stage (h₀) (ind j)).V (restore W z)) (u:UV) = 0
  rw [← (h₀).potential,← (h₀).potential]
  refine vanish_between (i:=ind j) (j:=ind (j+1)) (z:=z) (ε:=2*(d.site (j:=j+1) hj).S)
    (h₀) (d.level_le (j:=j+1) hj (Nat.le_succ _) hr) hu ?_ hv
  intro l hl
  have ht := (s.grid.increasing (show l+1 ≤ ind (j+1) from (Finset.mem_Ico.mp hl).2) (d.restart_level_open (k:=j+1) hj).le).trans
    (d.restart_front (k:=j+1) hj).1
  have hp := (d.site (j:=j+1) hj).positive
  rw [←d.site_time (j:=j+1) hj] at ht
  have hA : 1 ≤ (⌊A⌋₊:ℝ) := by
    have := Nat.lt_floor_add_one A
    linarith only [s.large,this]
  exact ((div_le_self (s.grid.pos _).le (one_le_pow₀ hA)).trans ht).trans_lt
    (lt_mul_of_one_lt_left hp (by norm_num))

theorem green_insert (hj : j < endIndex) (hr : Regime C N θ)
    {z : ℕ → Ω} {x : UnitTorus} (hv : z ∈ d.greenVacant hj x)
    {F : ℝ} (hw : WarmLeg (d.site (j:=j+1) hj) z x (A/2) F γ) :
    let a := d.site (j:=j+1) hj
    let b := d.site hj.le
    ‖Reading.inserted a b z x‖ ≤
      a.base*(‖a.b.V z-b.b.V z‖*(F/a.S*Real.exp (-(γ*(A/2)^2)))) := by
  intro a b
  obtain ⟨_,u,hu,he⟩ := hw
  let T := a.b.V z-b.b.V z
  have hq : T (u:UV) = 0 := d.quiet_patch hj hr hv hu
  have hh : Reading.pulse a x = (a.base:ℂ) • normalPulse a x := by
    rw [normalPulse,smul_smul,←Complex.ofReal_mul,mul_inv_cancel₀ a.base_pos.ne',
      Complex.ofReal_one, one_smul]
    rfl
  change ‖T (a.G z (Reading.pulse a x))‖ ≤ _
  rw [hh,map_smul,map_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg a.base_pos.le]
  refine mul_le_mul_of_nonneg_left ?_ a.base_pos.le
  rw [← sub_zero (T _),←hq,←map_sub]
  exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left he (norm_nonneg _))

end Board
end Gauge
end Critical.Shield.Method.Vary
