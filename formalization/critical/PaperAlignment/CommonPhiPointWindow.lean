import PaperAlignment.CommonPhiPointSpec

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace ContDiff
local instance commonPhiPointWindowFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

/-- Closed-strip coordinates and the strict interior mass condition.
The smaller kinetic subcube may be imposed by taking any subset. -/
structure Window (n : ℕ) (Cₘ x₀ L c Q : ℝ) (M D : KineticMatrix) : Prop where
  length : L ∈ Set.Icc (n:ℝ) (n+1:ℝ)
  positive : 0 < Q
  pair : Working.Pair n M D
  mass : |c-1| < Cₘ*Q*Real.exp (2*L)
  clock : |Working.offset L Q D| ≤ 3*x₀/4
  close : ∀ i j, |M i j - D i j| ≤ ((n:ℝ)^4)⁻¹/2

variable {A Cₘ x₀ : ℝ} {N : ℕ} {a' : Gauge W φ m B N}

def Cap (a : Gauge W φ m B n) (A : ℝ) (hL : 0 < L) (hQ : 0 < Q) (c : ℝ)
    (M D : KineticMatrix) : Prop :=
  let i := cutoff hL hQ
  ∀ p : AnchorSite a i (center i c M) D,
    ∀ (j : ℕ) (hj : j ≤ a.grid.k) (u : a.grid.arc j), u.val ≤ -(n/100) →
      |(p.interior.phiPlane p.lower p.upper p.matrix).capValue hj u| ≤ 3*A/4*Q

theorem Window.site (h : Window N Cₘ x₀ L c Q M D) (a' : Gauge W φ m B N)
    (hβ : β ≤ 1/100) (hC : 0 < Cₘ) (hx : x₀ ≤ 1/3)
    (hN : 2*Cₘ * (2*Real.pi)^2 ≤ (N:ℝ)) :
    let i := cutoff (a'.pos.trans_le h.length.1) h.positive
    AnchorSite a' i (center i c M) D := by
  intro i
  have he : i.length = L := length_eq _ _
  have hx' : |i.y * Real.sqrt D.det / i.length - 1| ≤ 1/4 := by
    unfold i
    rw [clock_eq,clock_offset]
    exact h.clock.trans (by linarith only [hx])
  refine site_of_near (x:=center i c M) (C:=2*Cₘ) (by positivity) hβ a'
    (he.symm ▸ h.length.1) (by rw [he,Nat.floor_natCast]; exact h.length.2) hN h.pair.reference
    (by rw [center_matrix h.pair.symm]; exact h.pair.near) hx' rfl ?_
  have hm : |c-1| < Cₘ*(coupling i.strength i.ε)^2*(i.ε⁻¹)^2 := by
    unfold i
    rw [mass_unit]
    exact h.mass
  exact hm.trans_eq (by simp only [center]; ring)

theorem Window.data (h : Window N Cₘ x₀ L c Q M D) (hL : 0 < L)
    (p : AnchorSite a' (cutoff hL h.positive) (center (cutoff hL h.positive) c M) D)
    (hh : Cap a' A hL h.positive c M D) :
    chart L c Q M D ∈ MovingCap.admissible a' ∧
    chart L c Q M D ∈ MovingCap.physical a' A x₀ ∧
    Delayed.Site a' A x₀ Cₘ (cutoff hL h.positive) c D M := by
  let i := cutoff hL h.positive
  obtain ⟨h₁,h₂,_⟩ := p.coordinates_physical h.pair.reference h.pair.symmetric rfl A x₀
  have he : (center i c M).2.1^2 = Q := by
    change (coupling i.strength i.ε)^2 = Q
    unfold i
    rw [coupling_eq,Real.sq_sqrt h.positive.le]
  have hx : p.peakCap ≤ 3*A/4*Q := by
    obtain ⟨j,hj,u,hu,hu'⟩ := p.capRange_mem.mp p.peakCap_mem
    exact hu' ▸ hh p j hj u hu
  have h₂' := h₂.mpr ⟨⟨by rw [he]; exact hx,by rw [clock_eq,clock_offset]; exact h.clock⟩,
    by rw [center_matrix h.pair.symm]; exact h.close⟩
  refine ⟨?_,?_,by rw [length_eq]; exact h.length,h.pair.reference,h.pair.symmetric,
    h.pair.symm,by rw [mass_unit]; exact h.mass,h₂'⟩
  · rw [←chart_eq hL h.positive]; exact h₁
  · rw [←chart_eq hL h.positive]; exact h₂'

end FrozenMatrix
end Critical.Shield.Prescribed
