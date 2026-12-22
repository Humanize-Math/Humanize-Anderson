import PaperAlignment.EarlierBriefWarmInputs
import PaperAlignment.EarlierFocusedClosed

/-! Each prefix of the actual frozen velocity is controlled by one deterministic integral of short-heat input entries and a scalar remainder. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierBriefWarmSingleUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 5600000
set_option Elab.async false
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


open Shot
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)

variable {σ U F G c ξ J₀ C₀ δ₀ : ℝ} {a : EarlierDrift}
variable {v z z' : ℕ → Ω} {b x : UnitTorus}

def briefWarmProbe (d : Board s w N θ M) (hσ : 0 < σ) (hi : i ≤ endIndex) (X : TangentV)
    (x : UnitTorus) (y : ℝ) (a : EarlierDrift) (v : ℕ → Ω) :=
  let W := stripWarmKernel a.hκ (d.site hi).S (Real.exp y) a.L (Real.exp (2*a.κ)) A (A^3) (x,x)
  ∫ u, W u * ‖d.briefWarmEntry hσ hi X u v‖ ∂ν₂

def BriefWarmReserve (d : Board s w N θ M) (hi : i ≤ endIndex) (X : TangentV)
    (y : ℝ) (a : EarlierDrift) (δ₀ ξ : ℝ) (v : ℕ → Ω) (J : ℝ) :=
  let r := Real.exp y
  let T := d.current hi hi X v
  let b := d.site hi
  0 ≤ J ∧ Real.exp A * (pulseLoss (r^2) b.S (a.L*A^2) A a.γ*(b.S*‖T‖)) ≤ J ∧
    ∀ j ∈ Finset.Ico (ind i) (s.grid.firstFace y),
      d.focusTail hi X v δ₀ ξ j ≤ J/scaling w A (r₀) X

variable {d} {e}

theorem brief_single_chain {hi : i ≤ endIndex} {X : TangentV} (hσ : 0 < σ) (hσ' : σ ≤ 1/32)
    (hA : 10 ≤ A) (hn : 1200^(2*n) ≤ A)
    (hu : Real.exp y ≤ rad (k+1)) (hJ : 1 ≤ J₀*(⌊A⌋₊:ℝ)^2)
    (hk : s.grid.firstFace y ≤ ind (k+1)) (hw : (d.site hi).S ≤ (Real.exp y)^2)
    (hy : Real.exp y ≤ 1) (hδ : 0 ≤ δ₀) (hg : 0 ≤ G) (hl : 0 ≤ L)
    (g : d.RateGates e b z z' U K F G L c ξ) (hU : 0 ≤ U) (hv : v = z ∨ v = z')
    (h' : d.room.self_of_nhds.EarlierFocusBulk J₀ C₀ δ₀ a.L a.κ a.γ)
    (h₁ : d.room.self_of_nhds.Vacant v x (A^4*rad (k+1)) (100*rad i^2) (ind i) (ind (k+1)))
    (h₂ : d.EarlierProbeState (y:=y) i hi X v)
    (h₃ : d.ChangeCells i hi X y n x v)
    (h₄ : d.BriefWarmReserve hi X y a δ₀ ξ v J) :
    let V := focusGrowth q.setup.M G L C₀ n*
      ((d.briefWarmProbe hσ hi X x y a v+J)/(scaling w A (r₀) X*(Real.exp y)^2))
    innerCharge s x (A^2*Real.exp y) (Finset.Ico (ind i) (s.grid.firstFace y))
      (fun _ => 0) (d.inserted hi X v) ≤ V ∧
      ∀ j ≤ s.grid.firstFace y, EarlierOn x (A^2*Real.exp y)
        (d.earlierFrozenPrefix hi X v j) V := by
  intro V
  have ha := s.pos
  have hb : 0 < scaling w A (r₀) X := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have hM : 0 ≤ d.briefWarmProbe hσ hi X x y a v := by
    refine integral_nonneg fun u => mul_nonneg ?_ (norm_nonneg _)
    exact (strip_warm_mass a.hκ (d.site hi).positive (Real.exp_pos y) (by positivity : 0 < A^3)
      (Real.exp_pos _).le (x,x) a.L A).2.1 u
  let Z := (d.briefWarmProbe hσ hi X x y a v+J)/(scaling w A (r₀) X*(Real.exp y)^2)
  have hZ := div_nonneg (add_nonneg hM h₄.1) (mul_nonneg hb.le (sq_nonneg (Real.exp y)))
  have hfund : d.focusAbsolute hi X x v (Real.exp y) a.L a.κ a.γ ≤ Z := by
    refine (le_div_iff₀' (by positivity : 0 < scaling w A (r₀) X*(Real.exp y)^2)).mpr
      ((focus_absolute_funded a (Real.exp_pos y)).trans ?_)
    exact (d.brief_warm_fund hσ hσ' a (Real.exp_pos y) hy hw).trans (add_le_add le_rfl h₄.2.1)
  have ht : J/scaling w A (r₀) X ≤ Z := div_le_div₀ (add_nonneg hM h₄.1)
    (le_add_of_nonneg_left hM) (by positivity) (mul_le_of_le_one_right hb.le
      (pow_le_one₀ (Real.exp_pos _).le hy))
  obtain ⟨H,hH,hI,hh,_,hq,_⟩ := d.earlier_lit_list e h₃ h₃
  have hR₀ := le_mul_of_one_le_left (Real.exp_pos y).le (one_le_pow₀ (by linarith only [hA] : 1 ≤ A) (n:=2))
  have hS₀ : 1200^(2*n)*(A^2*Real.exp y) ≤ A^3*Real.exp y :=
    (mul_le_mul_of_nonneg_right hn (by positivity)).trans_eq (by ring)
  exact earlier_focus_magnitude g hU hv hH hq hR₀ hS₀ le_rfl hZ hδ hg hl h₂
    (fun j hj => earlier_focus_absolute (e:=e) hA hu hJ hk h₁ h₁
      (Or.inl rfl) hδ a.hκ h' (hI hj) (hh j hj) ((h₄.2.2 j (hI hj)).trans ht) hfund)

#print axioms brief_single_chain


end Board
end Gauge
end Critical.Shield.Method.Vary
end