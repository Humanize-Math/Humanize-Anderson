import PaperAlignment.EarlierFocusedMagnitude
import PaperAlignment.EarlierFocusedFunds
import PaperAlignment.EarlierFocusedBulk
import PaperAlignment.EarlierFocusedJoint

/-! One spatial envelope for every active layer and every probe center. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierFocusedAbsoluteUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000
set_option Elab.async false

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces

open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)

local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y

variable {κ G Y m₀ D : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "dir" => Directions (last+1)
local notation "π₀" => coord (last+1)

open Alarm.OffBall Alarm.Selection Shot

variable {K₀ : ℝ}

variable {x : UnitTorus} {z z' : ℕ → Ω} {H I : Finset ℕ}
local notation "r₁" => Real.sqrt (s.grid.t (j+1))

variable {F c ξ U₀ : ℝ} {d}

variable {V : Input} {γ η Z E K' : ℝ} {e}


variable {hi : i ≤ endIndex} {X : TangentV} {J₀ δ : ℝ} {w₀ : ℕ → Ω}
local notation "jt" => s.grid.t (j+1)
local notation "σ₀" => scaling w A (r₀) X
local notation "n₀" => (⌊A⌋₊:ℝ)

def focusAbsolute (d : Board s w N θ M) (hi : i ≤ endIndex) (X : TangentV)
    (x : UnitTorus) (z : ℕ → Ω) (r L κ γ : ℝ) :=
  let T := d.current hi hi X z
  let b := d.site hi
  focusUnit (r^2) b.S A L κ γ (scaling w A (r₀) X)
    (Real.exp (2*κ)*focusRms b.positive T (scaling w A (r₀) X) x (A^3*r) κ) (b.S*‖T‖)

def focusTail (d : Board s w N θ M) (hi : i ≤ endIndex) (X : TangentV)
    (z : ℕ → Ω) (δ ξ : ℝ) (j : ℕ) :=
  let V := passing w A (r₀) X
  earlierFormFee s j V (d.state hi X z j)*Real.exp (-ξ*A)/s.startTime +
    ‖d.earlierFrozenPrefix hi X z j‖*Real.exp (-(δ*(A^2/10)))

theorem focusTail_parts {D : ℝ} {hi : i ≤ endIndex} {X : TangentV} (hj' : j < s.grid.k)
    (hδ : 0 ≤ δ) (hr : Real.sqrt (s.grid.t (j+1)) ≤ Real.exp y)
    (h : d.focusTail hi X w₀ δ ξ j ≤ D) :
    earlierFormFee s j (passing w A (r₀) X) (d.state hi X w₀ j)*Real.exp (-ξ*A) ≤ (s.grid.t (j+1))*D ∧
    ‖d.earlierFrozenPrefix hi X w₀ j‖*Real.exp (-(δ*(A^2*Real.exp y/(Real.sqrt (s.grid.t (j+1)))/10))) ≤ D := by
  let V := passing w A (r₀) X
  have hh := earlierFormFee_nn s j V (d.state hi X w₀ j)
  have ht := s.startTime_pos
  have ht' := Real.sqrt_pos.mpr (s.grid.pos (j+1))
  unfold focusTail at h
  dsimp only at h
  constructor
  · have hh' := (le_add_of_nonneg_right (by positivity)).trans h
    exact (div_le_iff₀' ht).mp hh' |>.trans
      (mul_le_mul_of_nonneg_right (s.grid.first _ hj') (le_trans (div_nonneg (mul_nonneg hh (Real.exp_pos _).le) ht.le) hh'))
  have hh' : A^2 ≤ A^2*Real.exp y/(Real.sqrt (s.grid.t (j+1))) :=
    (le_div_iff₀ ht').mpr (mul_le_mul_of_nonneg_left hr (sq_nonneg _))
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hh' (by norm_num)) hδ))) (norm_nonneg _)).trans
    ((le_add_of_nonneg_left (div_nonneg (mul_nonneg hh (Real.exp_pos _).le) ht.le)).trans h)

include e in
theorem earlier_focus_absolute {hi : i ≤ endIndex} {X : TangentV}
    (hA : 10 ≤ A) (hu : Real.exp y ≤ rad (k+1)) (hJ : 1 ≤ J₀*(n₀)^2)
    (hk : s.grid.firstFace y ≤ ind (k+1))
    (hv : d.room.self_of_nhds.Vacant z x (A^4*rad (k+1)) (100*rad i^2) (ind i) (ind (k+1)))
    (hv' : d.room.self_of_nhds.Vacant z' x (A^4*rad (k+1)) (100*rad i^2) (ind i) (ind (k+1)))
    (hV : w₀ = z ∨ w₀ = z') (hδ : 0 ≤ δ) (hκ : 0 < κ)
    (h : d.room.self_of_nhds.EarlierFocusBulk J₀ C δ L κ γ)
    (hj : j ∈ Finset.Ico (ind i) (s.grid.firstFace y))
    (hj' : d.EarlierLit x y z z' j)
    (h₁ : d.focusTail hi X w₀ δ ξ j ≤ Z)
    (h₂ : d.focusAbsolute hi X x w₀ (Real.exp y) L κ γ ≤ Z) :
    d.FocusMagnitude hi X x w₀ (A^2*Real.exp y) (A^3*Real.exp y) C δ Z ξ j := by
  obtain ⟨hl,hh⟩ := Finset.mem_Ico.mp hj
  have hj₀ : j ∈ Finset.Ico (ind i) (ind (k+1)) := Finset.mem_Ico.mpr ⟨hl,hh.trans_le hk⟩
  have hv₀ : d.room.self_of_nhds.Vacant w₀ x (A^4*rad (k+1)) (100*rad i^2) (ind i) (ind (k+1)) :=
    hV.elim (fun h => h.symm ▸ hv) (fun h => h.symm ▸ hv')
  have hs : (d.site hi).S ≤ jt ∧ (d.site hi).S ≤ J₀*(s.grid.t (j+1)) := by
    obtain ⟨a₀,ha₀,h₃|h₃⟩ := hj'
    · exact d.earlier_focus_band hi hj₀ hA hu hJ hv ha₀ h₃
    exact d.earlier_focus_band hi hj₀ hA hu hJ hv' ha₀ h₃
  have ht := (s.grid.onArc e.bound e.arc).before
  change s.grid.t (s.grid.firstFace y) ≤ RealAxis.HeatSymbol.time (-y) at ht
  rw [RealAxis.HeatSymbol.time,neg_neg] at ht
  have hτ := (s.grid.increasing hh e.bound).trans ht
  have hr := Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le,hτ⟩
  obtain ⟨h₄,h₅⟩ := focusTail_parts (hh.trans_le e.bound) hδ hr h₁
  refine ⟨h₄,h₅,?_⟩
  intro hj₁ a ha l f
  obtain ⟨h₆,h₇⟩ := h j hj₁ w₀ a l
  have hp : d.room.self_of_nhds.EarlierFocusedPrice hj₁
      (s.scheduled d.fit d.small hi).bound (s.scheduled d.fit d.small hi).arc
      a f w₀ w₀ L κ γ 1 := by
    intro σ hσ
    exact h₇ (ind i) hl _ (s.scheduled d.fit d.small hi).arc hs.1 hs.2
      (d.earlier_focus_vacant hi (hh.trans_le hk) hA hu hr hv₀ ha) hσ
  have hs' := hr.trans (le_mul_of_one_le_left (Real.exp_pos y).le
    (one_le_pow₀ (by linarith only [hA] : 1 ≤ A) (n:=3)))
  exact ⟨h₆,hp.single (T:=d.current hi hi X w₀) hτ hs' hκ (Shot.factor_pos A (r₀) w.2.1.2.1 X) ha h₂⟩

#print axioms earlier_focus_absolute

end Board
end Gauge
end Critical.Shield.Method.Vary