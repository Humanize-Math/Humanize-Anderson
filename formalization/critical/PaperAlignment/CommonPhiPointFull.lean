import PaperAlignment.CommonPhiPointSpec
import PaperAlignment.CommonPhiPriorDirection

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace ContDiff
local instance commonPhiPointFullFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable [StandardBorelSpace Ω] [Nonempty Ω]

/-- At every point in the full matrix window, the remaining two estimates
are needed only at points with the strict cap, including both faces. -/
theorem point_full (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hβ : β ≤ 1/100)
    {θ E J α : ℝ} (hθ : 0 < θ) (hs : θ ≤ 1/5000) (hE : 0 ≤ E) {Cₘ : ℝ} (hₘ : 0 < Cₘ)
    (hB : 0 ≤ m.width.B) (d₀ : Direct.List) (hJ : 1 ≤ J)
    (hδ : J*(8*(10*q.setup.δ)*(2*m.H+1)) < 1)
    (ha : 0 < α) (l : Direct.List) (Z : ℕ → ℕ → ℝ)
    (U : ℕ → ℕ → Finset ℕ) (hU : ∀ i j u, u ∈ U i j → j ≤ u)
    (hne : ∀ i j, (U i j).Nonempty)
    (small : ∀ i, Tendsto (Z i) atTop (𝓝 0)) :
    ∀ᶠ C : ℝ in atTop,
    ∀ᶠ b : ℕ in atTop, let m := Selection.method hB d₀ b m
    ∀ᶠ B in atTop, ∀ᶠ n : ℕ in atTop, ∀ (a : Gauge W φ m B n),
    ∀ A L c Q : ℝ, ∀ (hL : 0 < L) (hQ : 0 < Q),
      L ∈ Set.Icc (n:ℝ) (n+1:ℝ) →
      ∀ M D, Working.Pair n M D → |Working.offset L Q D| ≤ 1/4 →
      |c-1| < Cₘ*Q*Real.exp (2*L) →
      let i := cutoff hL hQ
      (∀ p : AnchorSite a i (center i c M) D, p.peakCap < A*Q →
        JointEstimates a hβ θ C J b ha l Z U i c D M) →
      ∃ p : AnchorSite a i (center i c M) D,
        let r := p.interior.allowed.data
        r.i = i ∧ r.c = c ∧ r.G = M ∧
        ((∀ (j : ℕ) (hj : j ≤ a.grid.k) (u : a.grid.arc j), u.val ≤ -(n/100) →
          |(p.interior.phiPlane p.lower p.upper p.matrix).capValue hj u| < A*Q) →
          PointTest p.index p.arc θ C E 70 L c Q M D) := by
  filter_upwards [phi_joint_direction W φ m hβ hθ hs hE 70 hₘ hB d₀ hJ hδ ha l Z U hU hne small]
    with C hC
  filter_upwards [hC] with b hb
  filter_upwards [hb] with B hB'
  filter_upwards [hB'] with n hn
  intro a A L c Q hL hQ hi M D hp hx hc i hdata
  have he : |i.y*Real.sqrt D.det/i.length-1| ≤ 1/4 := by
    unfold i
    rwa [clock_eq,clock_offset]
  obtain ⟨p,h₁,h₂,h₃,hd⟩ := hn a i (by unfold i; rwa [length_eq]) D hp.reference
    hp.symmetric he M hp.symm hp.near c (by unfold i; rwa [mass_unit])
  refine ⟨p,h₁,h₂,h₃,?_⟩
  intro hcap
  have hv := p.strict_cap_iff A
  have hq : (center i c M).2.1^2 = Q := by
    change (coupling i.strength i.ε)^2 = Q
    unfold i
    rw [coupling_eq,Real.sq_sqrt hQ.le]
  rw [hq] at hv
  exact point_of_direction hL hQ p hp.reference hp.symmetric (hd (hdata p (hv.mpr hcap)))

end FrozenMatrix
end Critical.Shield.Prescribed
