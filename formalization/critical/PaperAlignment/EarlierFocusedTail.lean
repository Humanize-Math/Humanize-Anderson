import PaperAlignment.EarlierFocusedAbsolute
import PaperAlignment.EarlierProbePrice

/-! Global errors in a focused layer are multiplied by either a panel or a far-field exponential. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierFocusedTailUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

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


def focusTailRate (q : Plan β) (A δ ξ t : ℝ) :=
  (earlierJetCoeff q 0 0/t + 1)*Real.exp (-ξ*A)/t + 2*Real.exp (-(δ*(A^2/10)))

theorem earlier_focus_tail {δ H₁ : ℝ} {hi : i ≤ endIndex} {X : TangentV} (hj : j < s.grid.k)
    (hv : ‖kinetic (passing w A (r₀) X).2.1‖ ≤ H₁)
    (hu : ‖d.state hi X z j‖ ≤ H₁) (hw : ‖d.earlierFrozenPrefix hi X z j‖ ≤ 2*H₁) :
    d.focusTail hi X z δ ξ j ≤ focusTailRate q A δ ξ s.startTime * H₁ := by
  let V := passing w A (r₀) X
  have ht := s.startTime_pos
  have hh := (earlier_jet_coeff (s:=s) (Q:=H₁) (Z:=1) hj
    (le_refl 0) (le_refl 0) V (d.state hi X z j) (0:Op) hv (by simpa using hu)).2.1
  simp only [add_zero,one_mul] at hh
  unfold focusTail focusTailRate
  dsimp only
  exact (add_le_add (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le) ht.le)
    (mul_le_mul_of_nonneg_right hw (Real.exp_pos _).le)).trans_eq (by ring)

theorem earlier_focus_prefix_budget {δ H₁ : ℝ} {hi : i ≤ endIndex} {X : TangentV}
    (hj : j < s.grid.k) (hl : ind i ≤ j) (hu : j ≤ s.grid.firstFace y)
    (hf : d.room.self_of_nhds.Follows z (passing w A (r₀) X) (d.state hi X z)
      (ind i) (s.grid.firstFace y))
    (hv : ‖forward (r₀) w.2.1.2.1 X‖ ≤ H₁)
    (hs : ∀ l ≤ s.grid.firstFace y, scaling w A (r₀) X*‖d.state hi X z l‖ ≤ H₁) :
    d.focusTail hi X z δ ξ j ≤ focusTailRate q A δ ξ s.startTime * (H₁/scaling w A (r₀) X) := by
  let σ := scaling w A (r₀) X
  let V := passing w A (r₀) X
  have hσ : 0 < σ := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have ht (l) (hl : l ≤ s.grid.firstFace y) : ‖d.state hi X z l‖ ≤ H₁/σ := (le_div_iff₀' hσ).mpr (hs l hl)
  refine earlier_focus_tail hj ?_ (ht j hu) ?_
  · have hh : ‖V‖ ≤ H₁/σ := by
      unfold V passing
      rw [norm_smul,norm_neg,Real.norm_of_nonneg (inv_nonneg.mpr hσ.le),div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left hv (inv_nonneg.mpr hσ.le)
    exact (norm_snd_le V.2.1.2).trans ((norm_snd_le V.2.1).trans
      ((norm_fst_le V.2).trans ((norm_snd_le V).trans hh)))
  have he : d.state hi X z j - d.state hi X z (ind i) = d.earlierFrozenPrefix hi X z j :=
    d.room.self_of_nhds.charges z V _ hf hl hu
  rw [←he,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (ht _ hu) (ht _ (hl.trans hu)))

end Board
end Gauge
end Critical.Shield.Method.Vary

end



/-! On a sufficiently wide deterministic panel, all global-state errors are below
the prescribed exponential remainder. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body Room MeanPath
set_option maxHeartbeats 850000

variable {β : ℝ} {q : Plan β} {δ : ℝ}

theorem focus_tail_rates (q : Plan β) (ξ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ A in atTop, ∀ {t : ℝ}, Real.exp (-(6*A)) ≤ t →
      focusTailRate q A δ ξ t ≤ 3*Real.exp ((13-ξ)*A) := by
  let c := earlierJetCoeff q 0 0
  have hc : 0 ≤ c := earlier_jet_coeff_nn q le_rfl le_rfl
  filter_upwards [eventually_ge_atTop (0:ℝ),eventually_ge_atTop (10*ξ/δ),
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (c+1))] with A hA hξ hu t ht
  have ht' := (Real.exp_pos _).trans_le ht
  have hv : c/t+1 ≤ Real.exp (7*A) := by
    refine le_trans (add_le_add (div_le_div_of_nonneg_left hc (Real.exp_pos _) ht) le_rfl) ?_
    have he := Real.one_le_exp_iff.mpr (by positivity : 0 ≤ 6*A)
    rw [Real.exp_neg,div_inv_eq_mul,show 7*A = A + 6*A by ring,Real.exp_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le)
    rw [add_mul,one_mul]
    exact add_le_add le_rfl he
  have hw : (c/t+1)*Real.exp (-ξ*A)/t ≤ Real.exp ((13-ξ)*A) := by
    refine (div_le_div₀ (by positivity : 0 ≤ Real.exp (7*A)*Real.exp (-ξ*A))
      (mul_le_mul_of_nonneg_right hv (Real.exp_pos _).le) (Real.exp_pos _) ht).trans_eq ?_
    rw [Real.exp_neg (6*A),div_inv_eq_mul,←Real.exp_add,←Real.exp_add]
    congr 1
    ring
  have hs : Real.exp (-(δ*(A^2/10))) ≤ Real.exp ((13-ξ)*A) := by
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hδ).mp hξ) hA,hA]
  exact (add_le_add hw (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2))).trans_eq (by ring)

theorem earlier_focus_tail_pay {A h H ξ t K n : ℝ}
    (hA : 10 ≤ A) (hn : n ≤ Real.exp A)
    (hh : 0 ≤ h) (hH : 0 ≤ H) (hξ : h + K + 80 ≤ ξ)
    (ht : 0 ≤ t) (ht' : t ≤ 3*Real.exp ((13-ξ)*A)) :
    t*(H+n*(2*(Real.exp ((h+39)*A)*H))) ≤ Real.exp (-K*A)*H := by
  have ha : 0 ≤ A := by linarith only [hA]
  have h₀ : H ≤ Real.exp A*(Real.exp ((h+39)*A)*H) :=
    (le_mul_of_one_le_left hH (Real.one_le_exp_iff.mpr (by positivity : 0 ≤ (h+39)*A))).trans
      (le_mul_of_one_le_left (by positivity) (Real.one_le_exp_iff.mpr ha))
  have h₁ : H+n*(2*(Real.exp ((h+39)*A)*H)) ≤
      3*(Real.exp A*(Real.exp ((h+39)*A)*H)) :=
    (add_le_add h₀ (mul_le_mul_of_nonneg_right hn (by positivity))).trans_eq (by ring)
  refine (mul_le_mul_of_nonneg_left h₁ ht).trans
    ((mul_le_mul_of_nonneg_right ht' (by positivity)).trans ?_)
  rw [show 3*Real.exp ((13-ξ)*A)*(3*(Real.exp A*(Real.exp ((h+39)*A)*H))) =
    9*(Real.exp ((13-ξ)*A)*Real.exp A*Real.exp ((h+39)*A))*H by ring]
  refine mul_le_mul_of_nonneg_right ?_ hH
  have h₂ : 9 ≤ Real.exp A := by linarith only [hA,Real.add_one_le_exp A]
  refine (mul_le_mul_of_nonneg_right h₂ (by positivity)).trans ?_
  rw [←Real.exp_add,←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hξ ha,ha]

end Critical.Shield.Method.Vary.Gauge.Board