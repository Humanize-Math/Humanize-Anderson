import Critical.TransitArcMassWeight
import PaperAlignment.MassVariables

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance massLocalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 880000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}
local notation "μ" => Method.supply P

open Trajectory.Chart (entries)
variable {M D : KineticMatrix} {c g Q : ℝ} {i : Cutoff}


open Method.Vary.Gauge
variable {θ R : ℝ}

variable {E : ℝ} {k : ℕ} {u : State → ℝ}

theorem mass_local (h : ∀ p ∈ massDomain β L R θ, ∀ z ∈ massDomain β L R θ,
    |u z - u p| ≤
      (E/massWeight L)*(‖kinetic z-kinetic p‖ + |physicalClock z-physicalClock p|/(k:ℝ)) +
        8*(2*Real.pi)^2*(|z.1-p.1| + R*|p.2.1-z.2.1|)*((Real.exp (-(β*L)))^2)⁻¹)
    (hb : β ≤ 1) (hL : 0 < L) (hR : 0 < R) (hE : 0 < E) :
    LocallyLipschitzOn (massDomain β L R θ) u := by
  intro x hx
  obtain ⟨K,t,ht,ht'⟩ :=
    (physicalClock_smooth hx.1 (positive_det hx hb hL)).exists_lipschitzOnWith
  have hw := massWeight_pos hL
  let C := (E/massWeight L)*(1 + (K:ℝ)/(k:ℝ)) +
        8*(2*Real.pi)^2*(1+R)*((Real.exp (-(β*L)))^2)⁻¹
  have hc : 0 ≤ C := by unfold C; positivity
  refine ⟨⟨C,hc⟩, massDomain β L R θ ∩ t,inter_mem_nhdsWithin _ ht,?_⟩
  apply LipschitzOnWith.of_dist_le_mul
  intro z hz p hp
  have h₀ : dist z.1 p.1 ≤ dist z p := le_max_left _ _
  have h₁ : dist z.2 p.2 ≤ dist z p := le_max_right _ _
  have h₂ : dist z.2.1 p.2.1 ≤ dist z p := le_trans (le_max_left _ _) h₁
  have h₃ : dist (kinetic z) (kinetic p) ≤ dist z p := le_trans (le_max_right _ _) h₁
  have h₄ := ht'.dist_le_mul z hz.2 p hp.2
  rw [Real.dist_eq] at h₀ h₂ h₄
  rw [dist_eq_norm] at h₃
  rw [Real.dist_eq]
  refine (h p hp.1 z hz.1).trans ?_
  have h₅ := add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add h₃
      (div_le_div_of_nonneg_right h₄ (Nat.cast_nonneg k)))
      (by positivity : 0 ≤ E/massWeight L))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add h₀ (mul_le_mul_of_nonneg_left h₂ hR.le))
      (by positivity : 0 ≤ 8*(2*Real.pi)^2)) (by positivity : 0 ≤ ((Real.exp (-(β*L)))^2)⁻¹))
  rw [abs_sub_comm p.2.1 z.2.1]
  refine h₅.trans_eq ?_
  change _ = C * dist z p
  unfold C
  ring

end Critical.Shield.Prescribed
