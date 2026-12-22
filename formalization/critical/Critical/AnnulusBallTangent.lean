import Critical.AnnulusBallCurrent

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularBallTangentFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable {p l o : ℕ}

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem short_scaling (X : TangentV) (s : Gauge W φ m B A) (w : Input) (r : ℝ) :
    scaling w A r X * shortSize s (passing w A r X) =
    shortSize s (forward r w.2.1.2.1 X) := by
  let V := forward r w.2.1.2.1 X
  let Z := scaling w A r X
  have hc : 0 < Z := Shot.factor_pos A r w.2.1.2.1 X
  change Z * (‖(-Z⁻¹) • V.1‖ + s.startTime * ‖(-Z⁻¹) • V.2.1.1‖ +
      ‖(-Z⁻¹) • V.2.1.2.1‖ + ‖(-Z⁻¹) • V.2.1.2.2‖) = _
  simp only [_root_.norm_smul,norm_neg,Real.norm_of_nonneg (inv_nonneg.mpr hc.le)]
  change _ = ‖V.1‖ + s.startTime*‖V.2.1.1‖+‖V.2.1.2.1‖+‖V.2.1.2.2‖
  field_simp

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem short_basic (s : Gauge W φ m B A) (v : Input) : shortSize s v ≤ 4*‖v‖ := by
  have h₁ : ‖v.2.1.1‖ ≤ ‖v‖ := (norm_fst_le v.2.1).trans ((norm_fst_le v.2).trans (norm_snd_le v))
  have h₂ : ‖v.2.1.2‖ ≤ ‖v‖ := (norm_snd_le v.2.1).trans ((norm_fst_le v.2).trans (norm_snd_le v))
  have h₃ := (norm_fst_le v.2.1.2).trans h₂
  have h₄ : ‖kinetic v.2.1‖ ≤ ‖v‖ := (norm_snd_le v.2.1.2).trans h₂
  have hu : s.startTime ≤ 1 := s.grid.start.ge.trans (s.grid.unit 0 (Nat.zero_le _))
  unfold shortSize
  linarith only [norm_fst_le v,h₃,h₄,h₁,mul_le_of_le_one_left (norm_nonneg v.2.1.1) hu]

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem early_vector (r : s.Room w) (hl : l ≤ s.grid.k) (hg : ‖w.2.1.2.1‖ ≤ 1)
    (hp : RateProbes s K) (z : ℕ → Ω) (v : Input) :
    ‖r.jet v s.surface l z‖ ≤ (1+allGain m K)^l * shortSize s v * ‖r.width z‖ := by
  have he := allGain_nn m K
  rw [Real.norm_of_nonneg (r.width_nn z),mul_assoc]
  refine (r.kinetic_jet hl z v hp).trans ?_
  exact mul_le_mul_of_nonneg_left (r.initial_short hg v z) (by positivity)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem early_global (r : s.Room w) (hl : l ≤ s.grid.k) (hg : ‖w.2.1.2.1‖ ≤ 1)
    (hp : RateProbes s K) (z : ℕ → Ω) (v : Input) :
    ‖r.tangentJet l z v‖ ≤ (1+allGain m K)^l * (4*basisCharge*‖v‖) * ‖r.width z‖ := by
  have hh := allGain_nn m K
  have h₁ : ∀ u : Input, ‖r.jet u s.surface l z‖ ≤
      ‖u‖*((1+allGain m K)^l*4*‖r.width z‖) := by
    intro u
    refine (early_vector r hl hg hp z u).trans ?_
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (short_basic s u) (by positivity)) (norm_nonneg _)).trans_eq (by ring)
  refine (Even.basis_price (Module.finBasis ℝ Input) (fun u => r.jet u s.surface l)
    z v h₁).trans_eq ?_
  unfold basisCharge
  ring

include d in
omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem early_tangent (hl : l ≤ s.grid.k) (hg : ‖w.2.1.2.1‖ ≤ 1)
    (hp : RateProbes s K) (hy : Even.Bound ν₀ p (h₀).width (A^5/s.startTime))
    (v : Input) {D : ℝ} (hd : shortSize s v ≤ D)
    (he : 4*basisCharge*‖v‖ ≤ Real.exp (24*A)*D)
    (hr : (1+allGain m K)^l ≤ A^o) :
    let T := fun z => (h₀).tangentJet l z v
    Even.Capped ((ν₀).restrict ((h₀).safe l)) p T ((A^(o+5)*D)/s.startTime) ∧
    Even.Capped ν₀ p T ((Real.exp (24*A)*(A^(o+5)*D))/s.startTime) := by
  intro T
  have hn := (shortSize_nn s v).trans hd
  have hA := s.pos
  have ht := s.startTime_pos
  constructor
  · have hh : ∀ᵐ z ∂(ν₀).restrict ((h₀).safe l), ‖T z‖ ≤ A^o*D*‖(h₀).width z‖ := by
      filter_upwards [(h₀).tangentJet_eq d.room hl v] with z hz
      exact (congrArg norm hz).trans_le ((early_vector (h₀) hl hg hp z v).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul hr hd (shortSize_nn s v) (by positivity))
          (norm_nonneg _)))
    refine ((hy.capped.mono_measure Measure.restrict_le_self).weighted (by positivity) hh).mono ?_
    rw [pow_add]; exact le_of_eq (by ring)
  · have hh : ∀ᵐ z ∂ν₀, ‖T z‖ ≤ A^o*(Real.exp (24*A)*D)*‖(h₀).width z‖ := by
      refine .of_forall fun z => (early_global (h₀) hl hg hp z v).trans ?_
      have hc := basisCharge_nn
      exact mul_le_mul_of_nonneg_right (mul_le_mul hr he (by positivity) (by positivity))
          (norm_nonneg _)
    refine (hy.capped.weighted (by positivity) hh).mono ?_
    rw [pow_add]; exact le_of_eq (by ring)

end Board
end Gauge
end Critical.Shield.Method.Vary

