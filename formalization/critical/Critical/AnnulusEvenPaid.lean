import Critical.AnnulusEvenNumber

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularEvenPaidFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 120000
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
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X

def Sensors (d : Board s w N θ M) (X : TangentV) (j : ℕ) (H c : ℝ) :=
  ∀ l ∈ between s N θ j, d.SensorPrice X (j+1) l H c

private theorem match_scale {u : ℝ} (hu : 0 < u) (x y b t : ℝ) :
    x*(u*y)*(b*(u⁻¹*t)) = x*y*(b*t) := by
  field_simp
  ring

theorem sensor_paid (hr : Regime C N θ) {c : ℝ} (hh : d.Higher X 256 H c)
    (hp : RateProbes s K) (hm : sensorCost q K ≤ Real.exp A)
    (ha : s.Account (Real.exp (2*A))) (hb : Real.exp (-A) ≤ (A^32)⁻¹)
    (he : credit m * (16 * coefficient β) ≤ A)
    (hu : d.Sensors X j H c) : d.LocalPaid X j H := by
  intro hj x
  let a := d.site (j:=j+1) hj
  let c₀ := (σ₀)
  have hc : 0 < c₀ := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have hh₀ : 0 ≤ H := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hh.1) (Real.exp_pos _)
  let t := between s N θ j
  have hm' := fun l (hl : l ∈ t) => d.local_mask_price hj
    (Finset.mem_Ico.mp hl).2 hh hp hm ha hb (hu l hl) x
  choose! Y hY hmom hY' using hm'
  refine ⟨fun z i => Y i z,.of_forall fun z l hl => ⟨hY l hl z,?_⟩,?_⟩
  · intro y hy _
    refine hY' _ hl _ _ (hy.trans ?_)
    have ht := (Real.sqrt_pos.mpr (s.grid.pos (l+1))).le
    have hx : A^2*A+1/10 ≤ A^4 := by
      have h₀' : 2 ≤ A := by linarith only [s.large]
      have h₁ := one_le_pow₀ (n:=3) (by linarith only [h₀'] : 1 ≤ A)
      linarith only [h₁,mul_le_mul_of_nonneg_right h₀' (by linarith only [h₁] : 0 ≤ A^3)]
    refine (add_le_add (mul_le_mul_of_nonneg_left (d.between_radius hr hj hl) (sq_nonneg _))
      le_rfl).trans ?_
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hx ht)
  let V (l : ℕ) := a.S * (c₀ * Shot.priceAt s l)
  have h₀' := fluctuation_nn m A
  have hM := q.setup.nonneg
  have hp' := a.positive
  let T (l : ℕ) z := V l * Y l z
  have ht (l) (hl : l ∈ t) : Even.Bound (d.pointLaw (j+1)) 128 (T l)
      (q.setup.M*A^2*(fluctuation m A*(2*((A^32)⁻¹*H)))) := by
    have hp₁ := s.grid.pos (l+1)
    have hv : 0 ≤ V l := by unfold V Shot.priceAt; positivity
    have hz := (hmom l hl).scale (V l)
    rw [Real.norm_of_nonneg hv] at hz
    refine hz.mono ?_
    refine le_trans (b:=a.S * Shot.priceAt s l * (fluctuation m A*(2*((A^32)⁻¹*H))))
      (le_of_eq ?_) (mul_le_mul_of_nonneg_right (d.between_cost hr hj hl) (by positivity))
    exact match_scale hc a.S (Shot.priceAt s l) (fluctuation m A) (2*((A^32)⁻¹*H))
  have hh' := (Even.Bound.uniform_sum (by decide) t ht).mono
    ((mul_le_mul_of_nonneg_right (d.between_card hj) (by positivity)).trans
      (credit_limit m hh₀ hr.ready.large d.fit.low he))
  convert hh'.capped using 1
  funext z
  simp only [localCost,Room.payment,Finset.mul_sum,V,T,a,c₀,t,between,mul_assoc]

end Board
end Gauge
end Critical.Shield.Method.Vary

