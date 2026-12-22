import PaperAlignment.CommonPhiVaryRates

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiVaryGlueFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable (σ E : ℝ) (D : Finset UnitTorusL2)

def Active (n θ C : ℝ) (z : Args) : Set Args :=
  Rates n θ C z ∩ ⋂ f ∈ D, {u | Secant.Direction (monitor hj hs σ f) z u (3*Real.exp (-n/10))}

theorem active_convex (z : Args) : Convex ℝ (Active hj hs σ D n θ C z) :=
  (rates_convex z).inter (convex_iInter fun _ => convex_iInter fun _ => direction_convex _ _ _)

def SmoothSelection (K : Set Args) (n θ C : ℝ) :=
  ∃ (g : Args → Args) (T : Set Args), ContDiff ℝ ∞ g ∧ IsCompact T ∧
    (∀ y ∉ T, g y = slope 0) ∧ (∀ y, g y ∈ SpeedLimit n C) ∧
    ∀ y ∈ K, g y ∈ Active hj hs σ D n θ C y

theorem glue {K : Set Args} (hK : IsCompact K) (hn : 0 < n) (hC : 0 ≤ C)
    (h : ∀ z ∈ K, ∃ v : State, slope v ∈ SpeedLimit n C ∧
      (∀ᶠ y in 𝓝 z, slope v ∈ Rates n θ C y) ∧
      ∀ f ∈ D, SmallSlope hj hs z v σ f (3*Real.exp (-n/10))) :
    SmoothSelection hj hs σ D K n θ C := by
  have hb : slope 0 ∈ SpeedLimit n C := by
    refine ⟨rfl,rfl,?_⟩
    change ‖(0:MatrixData)‖ ≤ _
    rw [norm_zero]
    positivity
  have hh (z) (hz : z ∈ K) : ∃ d ∈ SpeedLimit n C,
      Secant.Direction (fun _ => 0) z d 0 ∧ ∀ᶠ y in 𝓝 z, d ∈ Active hj hs σ D n θ C y := by
    obtain ⟨v,hv,hr,ht⟩ := h z hz
    refine ⟨slope v,hv,.of_forall fun _ => by simp,?_⟩
    have hc (f) (hf : f ∈ D) :
        ∀ᶠ y in 𝓝 z, Secant.Direction (monitor hj hs σ f) y (slope v) (3*Real.exp (-n/10)) := by
      apply direction_open
      filter_upwards [ht f hf] with p hp
      rw [Real.dist_eq,mul_comm _ (3*Real.exp (-n/10))] at hp
      exact hp
    filter_upwards [hr,(D.eventually_all.mpr hc)] with y h₁ h₂
    exact ⟨h₁,mem_iInter₂.mpr h₂⟩
  obtain ⟨g,T,hg,hT,hb',hu,he⟩ :=
    Tangent.field hK speed_convex _ hb _ (active_convex hj hs σ D) hh
  exact ⟨g,T,hg,hT,hb',hu,fun y hy => (he y hy).1⟩

end MovingCap
end Critical.Shield.Prescribed
