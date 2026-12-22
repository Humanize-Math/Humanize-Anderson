import PaperAlignment.CommonPhiFrozenPaper
import PaperAlignment.CommonPhiInitialArc

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace ContDiff
local instance commonPhiInitialWindowFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {A Cₘ x₀ : ℝ} {N : ℕ} {a' : Gauge W φ m B N}

theorem FullWindow.site (h : FullWindow N Cₘ x₀ L c Q M D) (a' : Gauge W φ m B N)
    (hβ : β ≤ 1/100) (hC : 0 < Cₘ) (hx : x₀ ≤ 1/4)
    (hN : 2*Cₘ * (2*Real.pi)^2 ≤ (N:ℝ)) :
    let i := cutoff (a'.pos.trans_le h.length.1) h.positive
    AnchorSite a' i (center i c M) D := by
  intro i
  have he : i.length = L := length_eq _ _
  have hx' : |i.y * Real.sqrt D.det / i.length - 1| ≤ 1/4 := by
    unfold i
    rw [clock_eq,clock_offset]
    exact h.clock.trans hx
  refine site_of_near (x:=center i c M) (C:=2*Cₘ) (by positivity) hβ a'
    (he.symm ▸ h.length.1) (by rw [he,Nat.floor_natCast]; exact h.length.2) hN h.pair.reference
    (by rw [center_matrix h.pair.symm]; exact h.pair.near) hx' rfl ?_
  have hm : |c-1| < Cₘ*(coupling i.strength i.ε)^2*(i.ε⁻¹)^2 := by
    unfold i
    rw [mass_unit]
    exact h.mass
  exact hm.trans_eq (by simp only [center]; ring)


/-- The first arc is strictly interior, uniformly in the independent
reference matrix and simultaneously for all physical masses in the box. -/
theorem initial_window (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hβ : β ≤ 1/100)
    (hC : 0 < Cₘ) (hx : x₀ ≤ 1/4) :
    ∀ᶠ A : ℝ in atTop, ∀ᶠ n : ℕ in atTop, ∀ B : ℝ, 1 ≤ B → ∀ a : Gauge W φ m B n,
    ∀ (L c Q : ℝ) (M D : KineticMatrix) (h : FullWindow n Cₘ x₀ L c Q M D),
      let i := cutoff (a.pos.trans_le h.length.1) h.positive
      ∃ p : AnchorSite a i (center i c M) D, ∀ v : a.grid.arc 0,
        |(p.interior.phiPlane p.lower p.upper p.matrix).capValue (Nat.zero_le _) v| < A*Q/100 := by
  let D₀ := φ.exists_initialNoiseTest_scale.choose
  filter_upwards [eventually_gt_atTop (100*(Cₘ+(D₀^2+Cₘ)/(10*q.setup.δ)))] with A hA
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (2*Cₘ*(2*Real.pi)^2)),tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (2*(φ.radius+3)))] with n hN hn
  intro B hB a L c Q M D h i
  have p := h.site a hβ hC hx hN
  refine ⟨p,?_⟩
  intro v
  have hi : i.length = L := length_eq _ _
  have hu : 2*(φ.radius+3) < Real.exp i.length :=
    (hn.trans_le (h.length.1.trans_eq hi.symm)).trans_le (by linarith only [Real.add_one_le_exp i.length])
  rw [show Real.exp i.length = 1/i.ε from Real.exp_log (one_div_pos.mpr i.positive),
    lt_div_iff₀ i.positive,mul_comm _ i.ε] at hu
  have hd := φ.exists_initialNoiseTest_scale.choose_spec.2 _ i.positive hu
  have hm : |c-1| < Cₘ*(coupling i.strength i.ε)^2*(i.ε⁻¹)^2 := by
    unfold i
    rw [mass_unit]
    exact h.mass
  have hr := p.initial_arc hB v hC.le h.pair.symm hd hm.le
  have hq : (coupling i.strength i.ε)^2 = Q := by
    unfold i
    rw [coupling_eq,Real.sq_sqrt h.positive.le]
  refine hr.trans_lt ?_
  change (Cₘ+(D₀^2+Cₘ)/(10*q.setup.δ))*(coupling i.strength i.ε)^2 < _
  rw [hq]
  linarith only [mul_lt_mul_of_pos_right hA h.positive]

#print axioms initial_window
end FrozenMatrix
end Critical.Shield.Prescribed
