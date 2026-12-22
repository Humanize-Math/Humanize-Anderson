import PaperAlignment.CommonPhiReality

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiPastFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Tangent VaryMatrix
open scoped ContinuousMap
open Alarm Selection
open scoped ComplexConjugate
namespace PhiPlane
variable {hₐ : matrixCube Gₐ (1/8)} {w : Input} {j : ℕ} (h : PhiPlane a hₐ w)
  (hj : j < a.grid.k) (z : Space Ω)
local notation "τ" => a.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "α₀" => matrixHeat Gₐ hₐ

/-! Earlier tests on the actual anisotropic trajectory. -/

theorem prior_form (i k : ℕ) (hik : i ≤ k) (v : UnitTorusDomain) :
    Screen.form (h.layer i z) v ≤ Screen.form (h.layer k z) v := by
  let f := m.rawRule W a.grid (α₀) (⌊n⌋₊:ℝ)
  let hn := a.rolling_good.2.1.1
  induction k, hik using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    refine ih.trans ?_
    change Screen.form (h.layer k z) v ≤
      Screen.form ((Phi.stage f a.grid hₐ hn h.allowed.base (k+1)).A z) v
    rw [Phi.full_form]
    exact Screen.Change.increase _ (a.grid.pos _) _ _

def testWindow (j : ℕ) (i : Fin (a.grid.tiles j).n) (z : Space Ω) : Alarm.Window where
  a := (α₀)
  A := h.layer j z
  t := a.grid.t (j+1)
  pos := a.grid.pos _
  z := (a.grid.tiles j).center i
  probes := m.probes (Real.sqrt (a.grid.t (j+1)))
  radius := m.C*(⌊n⌋₊:ℝ)*Real.sqrt (a.grid.t (j+1))
  width := m.width.B*Real.sqrt (a.grid.t (j+1))

def medium (k : ℕ) (hk : k < a.grid.k) :
    Alarm.Medium (α₀) (h.stage k).ref (a.grid.t (k+1)) (δ₀) where
  U := h.phase k z
  symm := (h.stage k).symm z
  step := Classical.choice (Alarm.stage (h.stage k) z (a.grid.pos _) (mul_pos (by norm_num)
    q.setup.pos) (h.decision_gap hk z))

def earlier (hj : j < a.grid.k) (i : Fin (a.grid.tiles j).n) (z : Space Ω) (r : ℕ) :
    Selection.Step (h.testWindow j i z) (δ₀) where
  s := a.grid.t (j-(r+1)+1)
  d := (h.stage (j-(r+1))).ref
  p := h.medium z _ ((Nat.sub_le _ _).trans_lt hj)
  kinetic := by
    intro u
    let k := j-(r+1)
    obtain ⟨hG,hk⟩ := h.allowed.phiSymbol hₐ k
    change ‖((h.allowed.phiStrip hₐ).pre k).ref.D u‖ ≤ _
    rw [hk,matrixKinetic_eq_heat]
    have he := anisotropy hG hG (by norm_num) u
    linarith only [norm_sub_norm_le ((matrixHeat _ hG).D u) (bareDomainOperator 1 u),
      he,norm_nonneg (bareDomainOperator 1 u)]
  before := h.prior_form z _ _ (Nat.sub_le _ _)

include hj in
theorem phase_mem : a.grid.t j / (τ) ∈ Icc (1/(1+q.setup.g)) 1 := by
  have hp := a.grid.pos (j+1)
  have hg := q.setup.ratio
  refine ⟨(div_le_div_iff₀ (by positivity) hp).mpr ?_, (div_le_one hp).mpr
    (a.grid.step j hj).1⟩
  rw [one_mul,mul_comm (a.grid.t j)]
  exact (a.grid.step j hj).2

private theorem back_times {N σ : ℝ} (r : Mesh q.setup N σ)
    (j d : ℕ) (hj : j+d < r.k) :
    r.t (j+d) = (1+q.setup.g)^d*r.t j := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc,← r.full (j+d) hj,ih (by omega),pow_succ',mul_assoc]

theorem past_time (i : Fin (a.grid.tiles j).n) (r : ℕ) (hr : r+1 ≤ j) :
    (h.earlier hj i z r).ratio = (a.grid.t j / (τ)) / (1+q.setup.g)^r := by
  change a.grid.t (j-(r+1)+1) / (τ) = _
  have he : j-(r+1)+1+r = j := by omega
  have hh := back_times a.grid (j-(r+1)+1) r (by rw [he]; exact hj)
  rw [he] at hh
  have hg := q.setup.ratio
  have hp := a.grid.pos (j+1)
  rw [hh]
  field_simp <;> ring

end PhiPlane
end Critical.Shield.Prescribed
