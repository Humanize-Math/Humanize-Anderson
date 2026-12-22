import PaperAlignment.EarlierProbeCharge
import PaperAlignment.EarlierProbePrice

/-! No internal probe or insertion comparisons are required as inputs in the short window. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierProbeFiniteUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces


open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)



local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y


variable {κ G Y m₀ D : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "dir" => Directions (last+1)
local notation "π₀" => coord (last+1)

open Alarm.OffBall Alarm.Selection Shot


variable {K₀ : ℝ}





variable {x : UnitTorus} {z z' : ℕ → Ω} {H I : Finset ℕ}
local notation "r₁" => Real.sqrt (s.grid.t (j+1))




variable {F c ξ U₀ : ℝ} {d}



variable {V : Input} {γ η Z E K' K₁ : ℝ} {e}

def earlierJetPrice (q : Plan β) (n : ℕ) (K C G L : ℝ) :=
  (1+n*earlierMultiplier q.setup.M G L C)^n * (earlierJetCoeff q K C + (1+C))

theorem earlier_width_floor (z : ℕ → Ω) (h : s.Room w) : 1/s.startTime ≤ h.width z := by
  have ht := s.startTime_pos
  have hh : 1/s.startTime ≤ s.reserve :=
    div_le_div_of_nonneg_right (le_add_of_nonneg_left q.setup.bound) ht.le
  rw [Room.width]
  exact hh.trans (le_add_of_nonneg_right (by positivity))

theorem earlier_initial_finite (p : (h₀).ProbeWindow (obs) x z z' U₀ K' C γ η)
    (g : d.RateGates e x z z' U₀ K F G L c ξ)
    (hγ : 0 ≤ γ) (hK : 0 ≤ K') (hC : 0 ≤ C) (hG : 0 ≤ G) (hL : 0 ≤ L)
    (hR : Real.exp y ≤ R) (hU : 1200^(2*n)*R ≤ U₀) (hA : 1200^(2*n)*R ≤ A^3*Real.exp y)
    (hη : η ≤ E) (he : Real.exp (-(γ*(R/Real.exp y))) ≤ E)
    (hc : 1/c ≤ E) (hF : Real.exp (-ξ*A) ≤ s.startTime*E)
    (hT : EarlierOn x U₀ ((h₀).initialJet V s.surface z' - (h₀).initialJet V s.surface z) 0)
    {D' : Set (ℕ → Ω)} {Y : (ℕ → Ω) → ℝ}
    (h : d.BareObservation e D' n Y) (hz : z ∉ D') (hz' : z' ∉ D')
    (hw : ‖w.2.1.2.1‖ ≤ 1) (hp : RateProbes s K₁)
    (hj : (1+allGain m K₁)^(s.grid.firstFace y) ≤ A^l) :
    d.firstCharge x R y z z' V ≤ earlierJetPrice q (2*n) K' C G L *
      (A^l*((h₀).width z+(h₀).width z'))*shortSize s V*E := by
  obtain ⟨H,hH,_,hh⟩ := d.local_initial e h hz hz' x
  let P₀ := A^l*((h₀).width z+(h₀).width z')
  let B₀ := (earlierJetCoeff q K' C/s.startTime + (1+C)*P₀)*shortSize s V
  have ht := s.startTime_pos
  have h₁ := (h₀).width_nn z
  have h₂ := (h₀).width_nn z'
  have ha := s.pos
  have h₃ : 0 ≤ P₀ := by unfold P₀; positivity
  have h₄ := shortSize_nn s V
  have h₅ := earlier_jet_coeff_nn q hK hC
  have h₆ := q.setup.nonneg
  have h₇ := (Real.exp_pos _).le.trans he
  have h₈ : 0 ≤ earlierMultiplier q.setup.M G L C := by unfold earlierMultiplier; positivity
  have hV : ‖kinetic V.2.1‖ ≤ shortSize s V := le_add_of_nonneg_left (by positivity)
  have he' : 1/s.startTime ≤ P₀ := by
    refine (earlier_width_floor z (h₀)).trans ((le_add_of_nonneg_right h₂).trans ?_)
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith only [s.large]))
  have hB : B₀ ≤ (earlierJetCoeff q K' C+(1+C))*P₀*shortSize s V := by
    apply mul_le_mul_of_nonneg_right _ h₄
    rw [add_mul (earlierJetCoeff q K' C) _ P₀,div_eq_mul_one_div]
    exact add_le_add (mul_le_mul_of_nonneg_left he' h₅) le_rfl
  refine (earlier_initial_charge (V:=V) (Z:=B₀) p g hγ hK hC hG hL hR hU hA
    hη he hc hF hT hH (hh V) (by unfold B₀; positivity) ?_).trans ?_
  · intro j hj'
    have hv (u : ℕ → Ω) : ‖(h₀).jet V s.surface j u‖ ≤ A^l * shortSize s V * (h₀).width u := by
      have hh := early_vector (h₀) (hj'.le.trans e.bound) hw hp u V
      rw [Real.norm_of_nonneg ((h₀).width_nn u)] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((pow_le_pow_right₀ (le_add_of_nonneg_right (allGain_nn m K₁)) hj'.le).trans hj) h₄)
        ((h₀).width_nn u))
    exact earlier_jet_coeff (hj'.trans_le e.bound) hK hC V _ _ hV
      ((add_le_add (hv z) (hv z')).trans_eq (by unfold P₀;ring))
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hB h₇)
    (by positivity : 0 ≤ (1+(2*n:ℕ)*earlierMultiplier q.setup.M G L C)^(2*n))).trans_eq (by unfold earlierJetPrice P₀; ring)

#print axioms earlier_initial_finite
end Board
end Gauge
end Critical.Shield.Method.Vary