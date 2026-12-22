import Critical.SpatialRestartMonitor
import Critical.TangentThermalPrechoice
import Critical.TangentThermalPrestride
import Critical.AnnulusFrozenSpan
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialRestartGrossFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 500000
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




local instance spatialRestartGrossSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialRestartGrossBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

local notation "zone" => Room.safe (h₀) (level s N θ k)
local notation "raw" => Real.exp ((historyExponent m+41)*A)
local notation "sample" => (ℕ → Ω)


local instance spatialRestartGrossVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "torus" => (volume : Measure UnitTorus)
local notation "pairVol" => (Measure.prod (torus) (torus))


open Shot.Thermal
local notation "UV" => UnitTorusL2

local notation "ind" => level s N θ
variable {r : ℕ}
local notation "lag" => slotLag θ n r

local notation "Rk" => A^2*rad k
variable {d} {x : UnitTorus} {z : ℕ → Ω}
namespace Clearing


private theorem gross_price {r σ a Y c t : ℝ} (ha : 1 ≤ A) (hs : 0 < σ)
    (hu : 0 ≤ a) (hv : a ≤ Real.exp (8*A)*σ)
    (hy : Y+Real.exp ((r+10)*A) ≤ Real.exp ((r+11)*A))
    (hc : 0 ≤ c) (hc' : c ≤ Real.exp A)
    (ht : Real.exp (-(2*A)) ≤ t) :
    let E := Real.exp ((r+10)*A)*a + Real.exp ((r+39)*A)*σ
    Y*a + E ≤ Real.exp ((r+40)*A)*σ ∧
      c/t * (Y*a + E) ≤ Real.exp ((r+43)*A)*σ := by
  intro E
  have hh : Y*a + E ≤ Real.exp ((r+40)*A)*σ := by
    unfold E
    rw [←add_assoc,←add_mul]
    have hm : (Y+Real.exp ((r+10)*A))*a ≤ Real.exp ((r+39)*A)*σ := by
      refine (mul_le_mul hy hv hu (Real.exp_pos _).le).trans ?_
      rw [← mul_assoc,←Real.exp_add]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [ha])) hs.le
    refine (add_le_add hm le_rfl).trans ?_
    have h₂ : 2 ≤ Real.exp A := by linarith only [ha,Real.add_one_le_exp A]
    rw [← two_mul,← mul_assoc]
    refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right h₂
      (Real.exp_pos _).le).trans_eq ?_) hs.le
    rw [←Real.exp_add]; ring_nf
  refine ⟨hh,?_⟩
  have h₁ := (Real.exp_pos _).trans_le ht
  refine ((mul_le_mul_of_nonneg_left hh (div_nonneg hc h₁.le)).trans
    (mul_le_mul_of_nonneg_right (div_le_div₀ (Real.exp_pos _).le hc' (Real.exp_pos _) ht)
      (by positivity))).trans_eq ?_
  rw [←mul_assoc,←Real.exp_sub,←Real.exp_add];ring_nf

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem velocity_norm (hX : TangentV) :
    ‖forward (r₀) w.2.1.2.1 hX‖ ≤ Real.exp (8*A)*scaling w A (r₀) hX := by
  unfold scaling Shot.factor
  split
  · rename_i h; rw [h,norm_zero]; positivity
  rw [mul_comm,←div_le_iff₀ (Real.exp_pos _)]
  exact le_max_right _ _

theorem gross {hk : k ≤ endIndex} {hi : i ≤ k} (b : d.Clearing hk hi)
    (hr : d.ThermalReserve 256) (X : TangentV)
    (hf : 4/β^2 ≤ Real.exp A) (hN : 100*Real.log 2 ≤ Real.log N) :
    let E := Real.exp ((historyExponent m+43)*A) * scaling w A (r₀) X
    Capped ν₀ 256 (b.shifted X) E ∧
      ∀ j ≤ s.grid.k, Capped ν₀ 256 (d.supplied X (hi.trans hk) j) E := by
  let v := forward (r₀) w.2.1.2.1 X
  let σ := Shot.factor A (r₀) w.2.1.2.1 X
  let hi' := hi.trans hk
  let D := Real.exp ((historyExponent m+10)*A)*‖v‖ + Real.exp ((historyExponent m+39)*A)*σ
  intro E
  have hs : 0 < σ := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have hu := kineticCost_nn s
  have h₁ : ∀ j ≤ s.grid.k, Capped ν₀ 256 (d.supplied X hi' j) D := by
    intro j hj
    have h (z) : d.supplied X hi' j z = (h₀).tangentJet j z v-d.U hi' X j z := by
      have he (T : Op) : (σ:ℂ) • T = σ • T := by
        refine ContinuousLinearMap.ext fun f => ?_
        simp only [ContinuousLinearMap.smul_apply,Complex.coe_smul]
      simp only [supplied,Room.correctedJet]
      rw [he]; rfl
    rw [funext h]
    exact (hr.jet X j hj).sub (hr.response X hi' j hj) (by decide)
  have ht : Real.exp (-(2*A)) ≤ b.face.S := by
    rw [b.face_time]
    exact ((d.restart_floor hi' hN).trans (le_mul_of_one_le_left
      (d.site hi').positive.le (by norm_num : (1:ℝ) ≤ 4))).trans b.time
  obtain ⟨hd,hc⟩ := gross_price (by linarith only [s.large] : 1 ≤ A) hs
    (norm_nonneg v) (velocity_norm (w:=w) (N:=N) (A:=A) (θ:=θ) X) hr.retained.first (by positivity) hf ht
  refine ⟨?_,fun j hj => (h₁ j hj).mono (le_trans
    (le_add_of_nonneg_left (mul_nonneg hu (norm_nonneg _))) (hd.trans ?_))⟩
  · have hv : ‖kinetic v.2.1‖ ≤ ‖v‖ := (norm_snd_le v.2.1.2).trans
      ((norm_snd_le v.2.1).trans ((norm_fst_le v.2).trans (norm_snd_le v)))
    have htop : b.face.S ≤ 1 := by
      rw [b.face_time]
      exact ((s.grid.increasing b.recent (d.restart_level_open hk).le).trans
        (d.restart_front hk).1).trans (by
          rw [← d.site_time hk]
          exact under ((d.radius_upper hk).trans (by linarith only [s.pos])))
    have hp := b.face.positive
    refine Capped.mono ((h₁ b.cut b.open_cut.le).affine (by decide)
      (mul_nonneg hu (norm_nonneg v)) (by positivity) ?_) hc
    refine .of_forall fun z => ?_
    exact (Reading.sandwich_budget b.face z htop ((h₀).bounded b.open_cut.le (restore W z))
      v.2.1 (d.supplied X hi' b.cut z)).trans (mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hv hu) le_rfl) (by positivity))
  · exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [s.pos])) hs.le
end Clearing

end Board
end Gauge
end Critical.Shield.Method.Vary
