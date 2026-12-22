import PaperAlignment.CommonPhiVaryCurve

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiVaryTrackFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Trajectory
open scoped ENNReal
local notation "Slice" => ℝ × State
variable {X : ℝ} (p : a.Account X)

private theorem flat_reference {u w : ℝ} {γ : ℝ → Args} {g : Args → Args}
    (hv : ∀ t ∈ Icc u w, (g (γ t)).2 = 0)
    (hd : ∀ t ∈ Icc u w, HasDerivWithinAt γ (g (γ t)) (Icc u w) t) :
    ∀ t ∈ Icc u w, (γ t).2 = (γ u).2 := by
  have hc : ∀ y ∈ Icc u w, HasDerivWithinAt (fun t => (γ t).2)
      ((fun _ => (0:MatrixData)) y) (Icc u w) y := by
    intro y hy
    simpa [hv y hy] using (hd y hy).hasFDerivWithinAt.snd.hasDerivWithinAt
  intro t ht
  have hb := (convex_Icc u w).norm_image_sub_le_of_norm_hasDerivWithin_le
    hc (C:=0) (by simp) (left_mem_Icc.mpr (ht.1.trans ht.2)) ht
  simpa [sub_eq_zero] using hb

include p in
theorem variation_on_orbit {u w : ℝ} {D : Finset UnitTorusL2} {f : UnitTorusL2}
    {γ : ℝ → Args} {g : Args → Args} (hσ : 0 < σ) (hf : f ∈ D)
    (hb : ∀ t ∈ Icc u w, γ t ∈ admissible a)
    (ha : ∀ t ∈ Icc u w, g (γ t) ∈ Active hj hs σ D n θ C (γ t))
    (hv : ∀ t ∈ Icc u w, (g (γ t)).2 = 0)
    (hd : ∀ t ∈ Icc u w, HasDerivWithinAt γ (g (γ t)) (Icc u w) t) :
    eVariationOn (monitor hj hs σ f ∘ γ) (Icc u w) ≤
      ENNReal.ofReal (3*Real.exp (-n/10)*(w-u)) := by
  let r := (γ u).2
  let b := fun t => (γ t).1
  have he (t) (ht : t ∈ Icc u w) : (b t,r) = γ t := by
    rw [show r = (γ t).2 from (flat_reference hv hd t ht).symm]
  have hh : EqOn (monitor hj hs σ f ∘ γ) (slice hj hs r σ f ∘ b) (Icc u w) :=
    fun t ht => congrArg (monitor hj hs σ f) (he t ht).symm
  rw [eVariationOn.eq_of_eqOn hh]
  apply variation_on_slice hj hs p (g:=g) (θ:=θ) (C:=C) hσ hf
  · intro t ht
    rw [he t ht]
    exact hb t ht
  · intro t ht
    rw [he t ht]
    exact ha t ht
  · intro t ht
    rw [he t ht]
    exact hv t ht
  intro t ht
  rw [he t ht]
  simpa [b] using (hd t ht).hasFDerivWithinAt.fst.hasDerivWithinAt

end MovingCap
end Critical.Shield.Prescribed
