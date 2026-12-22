import Critical.TangentThermalGateStep
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentThermalGateTailFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000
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


local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
local notation "history" => Room.records (h₀) (r₀)

open Cubic.Warm


open Tangent.Even
local notation "Op" => UnitTorusOperator

open Shot.Thermal
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {i l : ℕ} {c : ℝ} {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ]


variable {t γ : ℝ} {o : ℕ}

def gatePrice (q : Plan β) (A S : ℝ) (o : ℕ) :=
  (heatPeak/β)*(heatPeak/β+1)*q.setup.M*A^o / S^3

def gateError (A γ : ℝ) := Real.exp A^14*Real.exp (-(γ*A^2))

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem gate_tail (hl : l ≤ s.grid.k) (ht : t ∈ s.grid.arc l)
    (hp : (h₀).Port hl ht γ) (he : Real.exp A^7*Real.exp (-(γ*A^2)) ≤ 1)
    (U V : Z₀ → Op) (z : Z₀) (p : Ends) (hh : 0 ≤ H)
    (hV : ∀ f : UnitTorusDomain, Screen.Supported f (testing (Room.saved (s:=s) l) p.2) →
      ‖(V z-U z) (f:H₀)‖ ≤ q.setup.M*A^o / radiusTime t*H*‖(f:H₀)‖) :
    let a := (h₀).contact hl ht
    ‖Shot.changeJet a U V p z‖ ≤ gatePrice q A (radiusTime t) o * H +
      gateError A γ * ‖V z-U z‖ := by
  intro a
  let S := radiusTime t
  let κ := heatPeak/β
  let f := fun x => a.G z (Shot.markedSource a x)
  have hS : a.S = S := by
    change RealAxis.HeatSymbol.time (-t) = _
    rw [RealAxis.HeatSymbol.time,neg_neg]
    rfl
  have hs : 0 < S := Alarm.Mass.pos t
  have h1 : S ≤ 1 := hS.symm.le.trans ((h₀).observation_time hl ht)
  have hh' (x : UnitTorus) : ‖f x‖ ≤ κ/S := by
    rw [← hS]
    exact released_source a ((h₀).observation_time hl ht) z x
  have hk : 0 ≤ κ/S := (norm_nonneg _).trans (hh' p.1)
  obtain ⟨u,hu,hu'⟩ := hp.tail z p.2
  have hn : ‖(u:H₀)‖ ≤ (κ+1)/S := by
    rw [add_div]
    have hb : ‖(u:H₀)‖ ≤ ‖(u:H₀)-f p.2‖ + ‖f p.2‖ := by
      simpa only [sub_add_cancel] using norm_add_le ((u:H₀)-f p.2) (f p.2)
    refine hb.trans ?_
    rw [norm_sub_rev,add_comm]
    exact add_le_add (hh' _) ((hu'.trans he).trans (one_le_div hs |>.mpr h1))
  have hd := (hV u hu).trans (mul_le_mul_of_nonneg_left hn
    (mul_nonneg (div_nonneg (mul_nonneg q.setup.nonneg (pow_nonneg s.pos.le _)) hs.le) hh))
  have hr := ((V z-U z).le_opNorm _).trans (mul_le_mul_of_nonneg_left hu' (norm_nonneg _))
  change ‖⟪f p.1,(V z-U z) (f p.2)⟫_ℂ‖ ≤ _
  rw [← sub_add_cancel (f p.2) (u:H₀),map_add,inner_add_right]
  refine (norm_add_le _ _).trans ?_
  rw [add_comm]
  exact add_le_add ((norm_inner_le_norm _ _).trans
    ((mul_le_mul (hh' _) hd (norm_nonneg _) hk).trans_eq (by
      change κ/S*(q.setup.M*A^o/S*H*((κ+1)/S)) = κ*(κ+1)*q.setup.M*A^o/S^3*H
      ring))) ((norm_inner_le_norm _ _).trans
    ((mul_le_mul (hp.bounded z p.1) hr (norm_nonneg _) (by positivity)).trans_eq (by
      unfold gateError;ring)))

variable {d}
theorem Scalable.supplied16 (h : d.Scalable X H c)
    (hi : i ≤ endIndex) (hl : l ≤ s.grid.k) :
    Capped ν₀ 16 (d.supplied X hi l) (2*(Real.exp (c*A)*H)) := by
  let a := Shot.factor A (r₀) w.2.1.2.1 X
  obtain ⟨Y,hY,hy⟩ := (h.2.1 l hl).sub (h.2.2 hi l hl) (by decide)
  rw [two_mul]
  refine ⟨Y,hY.limit (by decide),?_⟩
  have he (T : Op) : (a:ℂ) • T = a • T := by
    refine ContinuousLinearMap.ext fun f => ?_
    simp only [ContinuousLinearMap.smul_apply,Complex.coe_smul]
  filter_upwards [hy] with z hz
  simp only [Board.supplied, Room.correctedJet]
  rw [he]
  exact hz

end Board
end Gauge
end Critical.Shield.Method.Vary
