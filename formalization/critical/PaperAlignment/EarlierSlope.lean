import Critical.AnnulusFreeGradientTwinPanel

/-! A signed probe evaluation for arbitrary kinetic and potential tangents, including two different samples. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierSlopeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


namespace Room
open Shot VaryMatrix
open Frozen.Reference (insertion slope)
variable (h : s.Room w)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2


open Shot.Backheat
open scoped ContinuousMap
variable {x : UnitTorus} {R : ℝ} {f : UnitTorusDomain}


open Spatial.Gate
variable {i : ℕ} {u : UnitTorusL2} {C T D₀ M : ℝ} {z : ℕ → Ω}
local notation "μ" => (volume : Measure UnitTorus)
local notation "σ₀" => s.grid.t (i+1)
local notation "r₀" => Real.sqrt (σ₀)
local notation "r₁" => Real.sqrt τ
local notation "range₀" => m.C*(⌊A⌋₊:ℝ)*(r₁)

set_option Elab.async false
variable {hj : j < s.grid.k} {F ρ : ℝ}


variable {z' : ℕ → Ω} {U E : ℝ}


variable {L Y : ℝ}


variable {G : ℝ}


def earlierRow (hj : j < s.grid.k) (z : ℕ → Ω) (v : Input) (D : Op) (f : H) :=
  -(Screen.form (insertion v D) (Frozen.Reference.vector h hj z h.frozen_above f))/(τ)

def earlierFormFee (s : Gauge W φ m B A) (j : ℕ) (v : Input) (D : Op) :=
  formPrice (s.grid.t (j+1)) (δ₀) (q.setup.potential/s.startTime) v D*(δ₀)/(s.grid.t (j+1))

theorem earlierFormFee_nn (s : Gauge W φ m B A) (j : ℕ) (v : Input) (D : Op) :
    0 ≤ earlierFormFee s j v D :=
  div_nonneg (mul_nonneg (formPrice_nonneg (s.grid.pos _) (hd₀)
    (div_nonneg q.setup.bound s.startTime_pos.le) v D) (hd₀).le) (s.grid.pos _).le

theorem earlierRow_eq (hj : j < s.grid.k) (z : ℕ → Ω) (v : Input) (D : Op) (f : H) :
    h.earlierRow hj z v D f =
      h.frozenInserted hj z v D (Frozen.Reference.adjusted h hj z h.frozen_above f) :=
  Frozen.Reference.full h hj z h.frozen_above v D f

variable {h}

theorem Panel.earlier_signed (p : h.Panel hj z M C F) (x : UnitTorus) (l : Fin (m.probes (r₁)).m)
    (v : Input) (D : Op) :
    let f := (m.probes (r₁)).p l x
    |h.frozenVectorRate j z v D x l - h.earlierRow hj z v D f| ≤ earlierFormFee s j v D*F := by
  intro f
  obtain ⟨ε,r,c,hf⟩ := p.test x l
  have he := Frozen.Reference.compression h hj z h.frozen_above v D f
    c.ne c.hr c.small c.margin c.ritz
  rw [← Frozen.Reference.full h hj z h.frozen_above v D f] at he
  refine he.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hf (earlierFormFee_nn s j v D)))
  have ht := s.grid.pos (j+1)
  have hd : 0 < (δ₀) := hd₀
  unfold earlierFormFee entryBound f
  exact le_of_eq (by field_simp; ring)

theorem Panel.earlier_pair (p : h.Panel hj z M C F) (p' : h.Panel hj z' M C F)
    (x : UnitTorus) (v v' : Input) (D D' : Op) (hU : 0 ≤ U) (hY : 0 ≤ Y)
    (hu : ∀ l, let f := (m.probes (r₁)).p l x
      |h.earlierRow hj z v D f - h.earlierRow hj z' v' D' f| ≤ U ∧
      |h.earlierRow hj z' v' D' f| ≤ Y) :
    ‖h.frozenVectorRate j z v D x - h.frozenVectorRate j z' v' D' x‖ ≤
      U + (earlierFormFee s j v D + earlierFormFee s j v' D')*F ∧
    ‖h.frozenVectorRate j z' v' D' x‖ ≤ Y + earlierFormFee s j v' D'*F := by
  have hf := p.nonneg
  have ha := earlierFormFee_nn s j v D
  have hb := earlierFormFee_nn s j v' D'
  constructor
  · rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro l
    rw [Pi.sub_apply,Real.norm_eq_abs]
    have h₁ := abs_le.mp (p.earlier_signed x l v D)
    have h₂ := abs_le.mp (p'.earlier_signed x l v' D')
    have h₃ := abs_le.mp (hu l).1
    rw [abs_le]
    constructor <;> linarith only [h₁,h₂,h₃]
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro l
  rw [Real.norm_eq_abs]
  have h₁ := abs_le.mp (p'.earlier_signed x l v' D')
  have h₂ := abs_le.mp (hu l).2
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂]

end Room
end Gauge
end Critical.Shield.Method.Vary