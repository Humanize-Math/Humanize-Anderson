import Critical.AnnulusFrozenTrackCell

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFrozenScalingFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




variable {D r : ℕ}

include d in
omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem within_previous (hk : k ≤ endIndex) (hr : Regime C N θ)
    (hi : i < s.grid.k) (a : Fin k) (hu : pause s N θ k i ≤ (a:ℕ)) :
    Real.sqrt (s.grid.t (i+1)) ≤ rad a := by
  have hh := a.isLt.trans_le hk
  have hp := d.pause_after hk hr hu a.isLt
  have hv := (s.grid.logPoint_mono hp).trans (s.scheduled d.fit d.small hh.le).arc.1
  rw [Mesh.logPoint,min_eq_left hi] at hv
  exact (Real.log_le_log_iff (Real.sqrt_pos.mpr (s.grid.pos _)) (d.fit.pos hh.le)).mp hv

include d in
omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem span_bound (hk : k ≤ endIndex) (hr : Regime C N θ)
    (hi : i < s.grid.k) (hdep : m.dependency ≤ A) (hD : r+3 ≤ D)
    (ht : s.grid.t (l+1) ≤ A^r*s.grid.t (i+1))
    (a : Fin k) (hu : pause s N θ k i ≤ (a:ℕ)) :
    m.dependency*(⌊A⌋₊:ℝ)*Real.sqrt t₀ ≤ A^D/2/lattice N A θ k a := by
  have ha : 2 ≤ A := by linarith only [s.large]
  have ha' : 1 ≤ A := by linarith
  have hp := s.pos
  have hv : Real.sqrt t₀ ≤ A^r*rad a := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (d.within_previous hk hr hi a hu) (by positivity))
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,ht.trans ?_⟩
    rw [mul_pow,Real.sq_sqrt (s.grid.pos _).le]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ (one_le_pow₀ ha') (by decide)) (s.grid.pos _).le
  have he : (A*A)*A^r ≤ A^D/2 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<2)]
    refine (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ A*A*A^r)).trans ?_
    rw [show A*A*A^r*A = A^(r+3) by rw [pow_add]; ring]
    exact pow_le_pow_right₀ ha' hD
  rw [div_eq_mul_inv _ (lattice N A θ k a:ℝ),lattice,inv_order (a.isLt.trans_le hk)]
  refine (mul_le_mul (mul_le_mul hdep (Nat.floor_le hp.le) (by positivity) hp.le)
    hv (by positivity) (by positivity)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right he (d.fit.pos (a.isLt.le.trans hk)).le

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem radii (hk : k ≤ endIndex) (hr : Regime C N θ)
    (hw : w ∈ Plate β J A) (hn : (k:ℝ) ≤ A) (hl : l < s.grid.k)
    (hi : i < s.grid.k) (hφ : 2*φ.radius ≤ A) (hm : m.d.φ.radius ≤ A)
    (hdep : m.dependency ≤ A) (hD : r+3 ≤ D)
    (ht : s.grid.t (l+1) ≤ A^r*s.grid.t (i+1)) :
    d.GuardRadii hk (pause s N θ k i) l D := by
  have ha : 2 ≤ A := by linarith only [s.large]
  have ha' : 1 ≤ A := by linarith
  have he : A^2/2 ≤ A^D/2/2 := by
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    refine (mul_le_mul_of_nonneg_left ha (sq_nonneg _)).trans ?_
    rw [← pow_succ]
    exact pow_le_pow_right₀ ha' (by omega)
  refine ⟨(d.template hk hn).1.trans he,?_,d.span_bound hk hr hi hdep hD ht⟩
  intro b hb a h₁
  exact (d.spread_channel hk hw hφ hm (hb.trans hl.le) (Fin.last b) a h₁).trans
    (div_le_div_of_nonneg_right he (by positivity))

end Board
end Gauge
end Critical.Shield.Method.Vary
