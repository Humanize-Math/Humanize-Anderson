import PaperAlignment.CommonPhiPointField

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace ContDiff
local instance commonPhiPointMotionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}


open Method Alarm
open Tangent.Match Lifts
namespace FrozenMatrix
variable {Q : ℝ} {M' : KineticMatrix}

local notation "Args" => (ℝ × State) × MatrixData
variable {c : ℝ} {M D : KineticMatrix}

variable {j : ℕ} (hj : j ≤ a.grid.k) (hs : -s ∈ a.grid.arc j)

/-- Writing out the global speed bound in the power convention of T:field. -/
theorem matrix_rate (hn : 0 < n) (C : ℝ) :
    C*(64/n)*n^(-1/200:ℝ) = (64*C)*n^(-1-1/200:ℝ) := by
  rw [sub_eq_add_neg,Real.rpow_add hn,Real.rpow_neg_one,neg_div]
  ring

/-- All rates use the ten independent real entries and their reflected
entries. The reference velocity is exactly zero and the field is the
unit length velocity off one compact set. -/
def Motion (F : Finset UnitTorusL2) (K : Set Args) (θ C : ℝ) (d : ℕ) :=
  ∃ (g : Args → Args) (T : Set Args), ContDiff ℝ ∞ g ∧ IsCompact T ∧
    (∀ y ∉ T, g y = ((1,0,0,0),0)) ∧
    (∀ y, (g y).1.1 = 1 ∧ (g y).2 = 0 ∧
      ∀ i k, |velocityMatrix (g y).1.2 i k| ≤ 64*C*n^(-1-1/200:ℝ)) ∧
    (∀ L c Q M D, (∀ i k, D i k = D k i) → chart L c Q M D ∈ K →
      let v := (g (chart L c Q M D)).1.2
      |v.1| * Tangent.Radii.radius n n θ 0 ^ 2 ≤ 2*n ∧
      |v.2.1 + coefficient D * Q^2| ≤ C*Q^2*n^(-1/200:ℝ) ∧
      ∀ i k, |velocityMatrix v i k| ≤ C*Q*n^(-1/200:ℝ)) ∧
    ∀ {u w : ℝ} (γ : ℝ → Args), (∀ t ∈ Icc u w, γ t ∈ K) →
      (∀ t ∈ Icc u w, HasDerivWithinAt γ (g (γ t)) (Icc u w) t) →
      ∀ f ∈ F, eVariationOn (MovingCap.monitor hj hs ((n^d)⁻¹) f ∘ γ) (Icc u w) ≤
        ENNReal.ofReal (3*Real.exp (-n/10)*(w-u))

theorem motion_of_field {F : Finset UnitTorusL2} {K : Set Args} {θ C : ℝ} {d : ℕ}
    (h : MovingCap.FieldOn hj hs F K θ C d) :
    Motion hj hs F K θ (MovingCap.enlarged C) d := by
  obtain ⟨g,T,hg,hT,hzero,hv,hk,hvar⟩ := h
  refine ⟨g,T,hg,hT,hzero,?_,?_,hvar⟩
  · intro y
    obtain ⟨hl,ha,hm⟩ := hv y
    rw [matrix_rate a.pos] at hm
    exact ⟨hl,ha,fun i k => (velocity_matrix_le _ i k).trans hm⟩
  · intro L c Q M D hd hD v
    obtain ⟨h₁,h₂,h₃⟩ := (hk _ hD).1
    have he : G (0,0,AnchorSite.coordinates D) = D :=
      center_matrix (i:=cutoff zero_lt_one zero_lt_one) (c:=0) hd
    change |v.2.1 + coefficient (G (0,0,AnchorSite.coordinates D))*Q^2| ≤ _ at h₂
    rw [he] at h₂
    exact ⟨h₁,h₂,fun i k => (velocity_matrix_le _ i k).trans h₃⟩

end FrozenMatrix
end Critical.Shield.Prescribed
