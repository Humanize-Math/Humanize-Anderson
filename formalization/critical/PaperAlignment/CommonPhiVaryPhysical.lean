import PaperAlignment.CommonPhiVaryField

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiVaryPhysicalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}

local notation "Input" => ℝ × State × State
open Method
local notation "P₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Q₀" => (Method.supply P)

open Tangent Alarm
open scoped ContDiff
open Lifts (MatrixData)
namespace MovingCap
local notation "Args" => (ℝ × State) × MatrixData
variable {C θ : ℝ} {j : ℕ} (hj : j ≤ a.grid.k) (hs : -s ∈ a.grid.arc j)

variable {i : Cutoff} {M' : KineticMatrix} {A x₀ c : ℝ}

private theorem center_ratio (d : Charts a)
    (hd : d.val = (AnchorSite.parameters i (center i c M'),AnchorSite.coordinates Gₐ))
    (hsym : ∀ l k, Gₐ l k = Gₐ k l) :
    ratio d = i.y * Real.sqrt Gₐ.det/i.length-1 := by
  have he : G (0,0,AnchorSite.coordinates Gₐ) = Gₐ := center_matrix (i:=i) (c:=0) hsym
  unfold ratio reference
  rw [hd]
  change Real.sqrt (G (0,0,AnchorSite.coordinates Gₐ)).det /
    (TwoLoop.Return.d₀ * i.length * (coupling i.strength i.ε)^2) - 1 = _
  rw [he,TwoLoop.Return.d₀,Cutoff.y]
  change Real.sqrt Gₐ.det / (1/(2*Real.pi^2) * i.length *
      (i.strength/Real.sqrt i.length)^2) - 1 = _
  rw [div_pow,Real.sq_sqrt i.length_pos.le]
  have hl := i.length_pos
  have hs := i.coupling_pos
  have hpi := Real.pi_pos
  field_simp
  ring

private theorem center_gap (d : Charts a)
    (hd : d.val = (AnchorSite.parameters i (center i c M'),AnchorSite.coordinates Gₐ))
    (hsym : ∀ l k, Gₐ l k = Gₐ k l) (hg : ∀ l k, M' l k = M' k l) (k l : Fin 4) :
    separation k l d = |M' k l - Gₐ k l| := by
  have he : G (0,0,AnchorSite.coordinates Gₐ) = Gₐ := center_matrix (i:=i) (c:=0) hsym
  unfold separation reference
  rw [hd]
  change |G (center i c M') k l - G (0,0,AnchorSite.coordinates Gₐ) k l| = _
  rw [he,center_matrix hg]

theorem physical_guards (hx : x₀ ≤ 1/3) (hsym : ∀ l k, Gₐ l k = Gₐ k l)
    (hg : ∀ l k, M' l k = M' k l)
    (hz : (AnchorSite.parameters i (center i c M'),AnchorSite.coordinates Gₐ) ∈ physical a A x₀) :
    |i.y * Real.sqrt Gₐ.det/i.length-1| ≤ 1/4 ∧
    ∀ l k, |M' l k - Gₐ l k| ≤ (n^4)⁻¹ := by
  obtain ⟨d,hh,hd⟩ := hz
  constructor
  · rw [← center_ratio d hd hsym]
    exact hh.1.2.trans (by linarith only [hx])
  intro l k
  rw [← center_gap d hd hsym hg]
  exact (hh.2 l k).trans (half_le_self (by positivity))

end MovingCap
end Critical.Shield.Prescribed
