import Critical.SpatialRestartOld
import Critical.SpatialRestartGreenBudget
import Critical.TangentThermalPrestride
import Critical.AnnulusFrozenSpan
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialRestartGreenTrialFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




local instance spatialRestartGreenTrialSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialRestartGreenTrialBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

local notation "zone" => Room.safe (h₀) (level s N θ k)
local notation "raw" => Real.exp ((historyExponent m+41)*A)
local notation "sample" => (ℕ → Ω)


local instance spatialRestartGreenTrialVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "torus" => (volume : Measure UnitTorus)
local notation "pairVol" => (Measure.prod (torus) (torus))


open Shot.Thermal
local notation "UV" => UnitTorusL2

local notation "ind" => level s N θ
variable {r : ℕ}
local notation "lag" => slotLag θ n r

/-- The measured entries required for the drift estimate. All moments are taken
on the restricted law at the new time, including those of the older response. -/
def GreenTrial (X : TangentV) (j : ℕ) (H : ℝ) : Prop :=
  800 ≤ N ∧ ∃ g : Green.Scheme β heatCost, Green.Ready g N ∧
   ∀ hj : j < endIndex,
    let a := d.site (j:=j+1) hj
    let b := d.site (j:=j) hj.le
    let V := d.current (j:=j) (k:=j+1) hj.le hj X
    let μ := d.pointLaw (j+1)
    ∀ p : PT, ∃ E T : ℝ, ∃ S : Set (ℕ → Ω),
       E ≤ 1 ∧ 0 ≤ E ∧ E*T ≤ N^(-1/5:ℝ)*H ∧
       Bound μ 128 (fun z=> b.S*‖V z‖) T ∧
       (∀ u:PT, Bound μ 128 (fun z=> Reading.report b.positive (V z) u) (N^(1/100:ℝ)*H)) ∧
       MeasurableSet S ∧
       (∀ᵐ z ∂μ.restrict Sᶜ, ∀ x∈({p.1,p.2}: Set UnitTorus),
           Green.Small a b z x (Real.exp (-a.s)) g.κ g.L (N^(-1/3:ℝ)) E) ∧
       (∀ u:PT, Bound (μ.restrict S) 128 (fun z=> Reading.report b.positive (V z) u) (N^(-1/5:ℝ)*H)) ∧
       Bound (μ.restrict S) 128 (fun z=> Green.image a b z (V z) p) (N^(-1/5:ℝ)*H)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem green_slender (hn : 800 ≤ N) (hk : k ≤ endIndex) :
    Alarm.Thermal.Slender (-(d.site hk).s) := by
  change Alarm.Thermal.Slender (- -Real.log (rad k))
  rw [neg_neg]
  have hu : Real.log (rad k) ≤ -8 := (d.radius_upper hk).trans (by linarith only [hn,d.fit.low])
  refine ⟨Real.exp_le_one_iff.mpr (hu.trans (by norm_num)),?_⟩
  have hh : 2*Real.pi ≤ Real.exp (-Real.log (rad k)) :=
    le_trans (by linarith only [hu,Real.pi_le_four]) (Real.add_one_le_exp _)
  rw [Real.exp_neg] at hh
  exact (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le).trans_eq (inv_mul_cancel₀ (Real.exp_pos _).ne')

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem green_prepared (hk : k ≤ endIndex) :
    ∀ z, Decay.Prepared ((d.site hk).b.V z) (Real.exp (-(d.site hk).s)) heatCost := by
  let p := s.scheduled d.fit d.small hk
  exact (h₀).prior_prepared p.bound p.arc (Real.exp_pos _) rfl

variable {d} in
theorem GreenTrial.green (h:d.GreenTrial X j H) (hr:Regime C N θ) (hm:0 ≤ H) (hj:j<endIndex)
    (hl:2*rad j ≤ rad (j+1)) (hu:(rad (j+1))^2/(rad j)^2 ≤ N^(1/10000:ℝ)) (x:PT) :
    eLpNorm (d.transferError hj X x) 128 (d.pointLaw (j+1)) ≤ ENNReal.ofReal (reserve N H) := by
  obtain ⟨hn,g,hg,hh⟩ := h
  obtain ⟨E,T,S,hE,hE₀,he,hT,hf,hS,hq,hr₀,hi⟩ := hh hj x
  let a := d.site (j:=j+1) hj
  let b := d.site (j:=j) hj.le
  have h₄ : 4*b.S ≤ a.S := by
    dsimp only [a,b]
    rw [d.site_time,d.site_time,show (4:ℝ) = 2^2 by norm_num,←mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (by norm_num) (d.fit.pos hj.le).le) hl 2
  have hu' : a.S/b.S ≤ N^(1/10000:ℝ) := by
    dsimp only [a,b]
    rwa [d.site_time,d.site_time]
  have hp := Real.rpow_nonneg (zero_le_one.trans hg.1) (-1/3:ℝ)
  letI : IsFiniteMeasure (d.pointLaw (j+1)) := by unfold pointLaw; infer_instance
  have hc := Green.blended g (h₀).cube (a:=a) (b:=b) rfl (d.site_ref hj) (d.site_pair hj)
    (d.green_slender hn hj) h₄ (d.green_prepared hj) x hp hE hE₀
    (d.carried_meas hj hr X) (d.error_meas hj hr X x) hT hf hS hq hr₀ hi
  have ht := (hc.mono (Green.budget g hg (div_nonneg a.positive.le b.positive.le) hu' hm he)).upper
  rw [show ((128:ℕ):ℝ≥0∞) = 128 by norm_num] at ht
  exact ht

end Board
end Gauge
end Critical.Shield.Method.Vary
