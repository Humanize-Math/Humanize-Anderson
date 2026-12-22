import Critical.AnnulusBallDepth

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularBallReadingFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 190000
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

open Shot.Backheat Room
variable {i l p o r : ℕ} {D : ℝ} 
local notation "σ₀" => scaling w A (r₀) X
local notation "τ" => s.startTime
local notation "F" => Tangent.Radii.count N A θ
local notation "U" => level s N θ

def rowPrice (s : Gauge W φ m B A) (M N : ℝ) (o : ℕ) :=
  Shot.readingCost (M*Real.log N) * (3*(4/β^2)*orbital s o)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem rowPrice_nn (s : Gauge W φ m B A) (M N : ℝ) (o : ℕ) : 0 ≤ rowPrice s M N o := by
  have ha := Shot.readingCost_pos (M*Real.log N)
  have he := orbital_nn s o
  unfold rowPrice; positivity

theorem packed_reading (hk : k ≤ endIndex) (hi : i < k)
    (hs : d.SafeCost) (hg : ‖w.2.1.2.1‖ ≤ 1) (hK : RateProbes s K)
    (hp : 128 ≤ p) (hy : Even.Bound ν₀ p (h₀).width (A^5/τ))
    (hD : shortSize s (forward (r₀) w.2.1.2.1 X) ≤ D) (he : 4*basisCharge*‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (24*A)*D)
    (hr : (1+allGain m K)^(level s N θ i) ≤ A^r)
    (hS : (d.site (hi.le.trans hk)).S ≤ A^o*τ)
    (hL : A^(r+5)*D ≤ L)
    (hU : Even.Capped ν₀ p (d.U (hi.le.trans hk) X (level s N θ i)) (L/τ))
    (x : UnitTorus) :
    Even.Bound ν₀ p ((d.walk X k i).read x) (rowPrice s M N o*L/σ₀) := by
  let hj := hi.le.trans hk
  let a := d.site hj
  let G := Real.exp (24*A)
  let c := 4/β^2 / a.S
  have h₁ := s.pos
  have h₂ := s.startTime_pos
  have hv := (shortSize_nn s (forward (r₀) w.2.1.2.1 X)).trans hD
  have hE := one_le_pow₀ (n:=r+5) (show 1 ≤ A by linarith only [s.large])
  have hd := (le_mul_of_one_le_left hv hE).trans hL
  have hℓ := hv.trans hd
  have hh : ‖kinetic (forward (r₀) w.2.1.2.1 X).2.1‖ ≤ L := by
    refine le_trans ?_ (hD.trans hd)
    exact le_add_of_nonneg_left (by positivity)
  have hG : 1 ≤ G := Real.one_le_exp_iff.mpr (by positivity)
  have hgp := zero_lt_one.trans_le hG
  have ha : L ≤ G*L := le_mul_of_one_le_left hℓ hG
  have hp' : p ≠ 0 := by omega
  have hl := (s.scheduled d.fit d.small hj).bound
  obtain ⟨hb,hf⟩ := d.early_tangent hl hg hK hy (forward (r₀) w.2.1.2.1 X) hD he hr
  have hs₁ : Even.Capped (d.pointLaw i) p (d.current hj hj X) (c*(orbital s o*L)) :=
    d.packed_current Measure.restrict_le_self hj X hp' hS hℓ hh
      (hb.mono (div_le_div_of_nonneg_right hL h₂.le)) (hU.mono_measure Measure.restrict_le_self)
  have hs₂ : Even.Capped ν₀ p (d.current hj hj X) (G*(c*(orbital s o*L))) := by
    refine (d.packed_current le_rfl hj X hp' hS (hℓ.trans ha) (hh.trans ha)
      (hf.mono (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL hgp.le) h₂.le))
      (hU.mono (div_le_div_of_nonneg_right ha h₂.le))).mono ?_
    unfold c a
    exact le_of_eq (by ring)
  refine (d.packed_row hs hk X hi hp hs₁ hs₂ x).mono ?_
  have h₃ := a.positive
  change Shot.readingCost _ * a.S * (3*(c*(orbital s o*L))) / σ₀ ≤ _
  unfold rowPrice c
  apply le_of_eq
  congr 1
  field_simp [h₃.ne',q.beta.ne']
  ring

end Board
end Gauge
end Critical.Shield.Method.Vary

