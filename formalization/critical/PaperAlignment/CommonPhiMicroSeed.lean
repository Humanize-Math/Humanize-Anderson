import PaperAlignment.CommonPhiMicroGaussian
import PaperAlignment.CommonPhiMicroBound

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiMicroSeedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Tangent VaryMatrix Lifts Tangent.Radii
open scoped ContinuousMap
namespace AnchorSite
variable {i : Cutoff} (p : AnchorSite a i x Gₐ) {θ : ℝ} (fit : Fit n n θ) (hβ : β ≤ 1/100)
local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "endIndex" => Tangent.Radii.count n n θ
local notation "rad" => Tangent.Radii.radius n n θ
local notation "ρ₀" => p.interior.phiPlane p.lower p.upper p.matrix

variable {A Cₘ x₀ : ℝ} {M' : KineticMatrix} {c : ℝ}
  (u : AnchorSite a i (center i c M') Gₐ)
  (hs : Delayed.Site a A x₀ Cₘ i c Gₐ M')
local notation "η₀" => u.interior.phiPlane u.lower u.upper u.matrix


open PhiPlane Micro

theorem price_zero : (η₀).barePrice 0 = c-1 := by
  let d := (η₀).allowed
  have hc : d.data.c = c := (values d.pos _ d.inside).1
  unfold barePrice
  change readMode (∫ y, d.base.V (restore W y) ∂(Seed.product P : Measure (ℕ → Ω))) = _
  simp_rw [Allowed.base,Seed.potential,restore_field,hc]
  exact initial_mean (Seed.copy W 0) φ d.data.i (a.start 0).hb.le (c-1)

include hs in
theorem scaled_seed (hB : 1 ≤ B) (hC : 0 ≤ Cₘ) :
    a.grid.t 0 * (η₀).barePrice 0 ≤ 64*Cₘ/n := by
  have hh := u.interior.allowed.clip
  have he : a.startTime * (i.ε⁻¹)^2 ≤ 1 := by
    rw [inv_pow,←one_div,Seed.inv_sq]
    refine le_trans (b:=a.startTime*(|(center i c M').1-1| + B*Real.exp (2*i.length))) ?_
      (hh.trans (by norm_num))
    exact mul_le_mul_of_nonneg_left ((le_mul_of_one_le_left (Real.exp_pos _).le hB).trans
      (le_add_of_nonneg_left (abs_nonneg _))) a.startTime_pos.le
  rw [price_zero u,a.grid.start]
  have hc := (le_abs_self (c-1)).trans hs.2.2.2.2.1.le
  refine (mul_le_mul_of_nonneg_left hc a.startTime_pos.le).trans ?_
  rw [mul_left_comm]
  refine (mul_le_of_le_one_right (mul_nonneg hC (sq_nonneg _)) he).trans ?_
  rw [le_div_iff₀ a.pos,mul_assoc,mul_comm (64:ℝ)]
  exact mul_le_mul_of_nonneg_left u.coupling_bound hC

include hs in
theorem scaled_faces (hA : 0 ≤ A) {k : ℕ} (hk : k ≤ terminalFace a) :
    (η₀).BothFaces k (48*A/n) := by
  intro j hj hj'
  have hu := (a.grid.logPoint_mono (hj.trans_le hk)).trans u.arc.1
  exact ⟨(u.below_peak hj'.le (arcEnd a j) hu).trans (u.physical_peak hs hA),
    (u.below_peak hj' (arcStart a (j+1)) hu).trans (u.physical_peak hs hA)⟩

end AnchorSite
end Critical.Shield.Prescribed
