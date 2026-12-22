import PaperAlignment.CommonPhiSlots
import PaperAlignment.CommonPhiTable
import PaperAlignment.CommonPhiShot
import Critical.PivotSchedule

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiSampledFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

include fit hβ in
theorem scheduled {j : ℕ} (hj : j ≤ endIndex) :
    a.Shot (Real.log (rad j)) := by
  obtain ⟨hl,hr⟩ := fit.brackets hj
  have ha := mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hj)) fit.width.le
  have hm := mul_nonneg (Nat.cast_nonneg (α := ℝ) j) fit.width.le
  have ht := fit.time_zero
  simp only [Tangent.Radii.phase,Nat.cast_zero,sub_zero] at ht hl hr
  have hi : a.grid.logPoint 0 ≤ Real.log (rad j) := by
    rw [Mesh.logPoint,min_eq_left (Nat.zero_le _)]
    refine Real.log_le_log (Real.sqrt_pos.mpr (a.grid.pos 0))
      (a.initial_radius.trans (le_trans ?_ hl))
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact Real.exp_le_exp.mpr (by linarith only [hm,ht,Real.log_pos fit.positive])
  have hs : a.grid.logPoint a.grid.k = -β*n := by
    rw [Mesh.logPoint,min_self,a.grid.stop,Real.sqrt_eq_rpow,← Real.exp_mul,Real.log_exp]
    ring
  have he : Real.log (rad j) ≤ a.grid.logPoint a.grid.k := by
    rw [hs,Real.log_le_iff_le_exp (fit.pos hj)]
    exact hr.trans (Real.exp_le_exp.mpr (by
      linarith only [ha,a.pos,mul_le_mul_of_nonneg_right hβ a.pos.le]))
  exact ⟨(a.grid.first_spec hi he).1,(a.grid.first_spec hi he).2⟩

def physicalSystem (j : ℕ) : Cubic.System (ℕ → Ω) Bloc :=
  let z := scheduled (a:=a) fit hβ (min_le_right j (endIndex))
  (ρ₀).slots z.bound (s:=-Real.log (rad (min j (endIndex))))
    (by rw [neg_neg]; exact z.arc) (rad 0)

def physicalTable {Y : ℝ} (hy : a.Account Y) (point : ℕ → Bloc → ℝ)
    (hp : ∀ i X, 0 ≤ point i X) : PhiTable (P₀) n n θ where
  fit := fit
  table := p.physicalSystem fit hβ
  good j := (ρ₀).slots_good _ _ _ hy
    (p.interior.phi_neighborhood p.lower p.upper p.matrix)
  point := point
  positive := hp

theorem final_index :
    a.grid.firstFace (Real.log (rad endIndex)) = terminalFace a := by
  rw [Tangent.Radii.radius,if_neg (Nat.lt_irrefl _),Real.log_exp,neg_div]
  rfl

end AnchorSite
end Critical.Shield.Prescribed
