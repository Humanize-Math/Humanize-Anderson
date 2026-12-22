import Critical.AnnulusFreeGradientTwinSign
import Critical.SpatialFourthPanel
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusTwinPanelInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable {h} {z' : ℕ → Ω} {U E : ℝ}

theorem Panel.reading (p : h.Panel hj z M C F) (x : UnitTorus) (l : Fin (m.probes (r₁)).m) :
    let f := (m.probes (r₁)).p l x
    |h.frozenVector j z x l - (⟪f,h.selected hj z f⟫_ℂ).re/τ| ≤ F/τ := by
  intro f
  obtain ⟨ε,r,c,hf⟩ := p.test x l
  have ht := s.grid.pos (j+1)
  have hd : 0 < δ₀ := hd₀
  have hh : r ≤ entryBound s j f r := by
    unfold entryBound
    rw [le_div_iff₀ hd,mul_comm r]
    apply mul_le_mul_of_nonneg_right _ c.hr.le
    refine q.setup.small.trans ?_
    have : 0 ≤ ‖f‖^2 * s.grid.t (j+1)/(10*q.setup.δ) := by positivity
    linarith only [this]
  have hr : r^2 ≤ r := by rw [sq]; exact mul_le_of_le_one_left c.hr.le c.small
  let a : Stage (decisionMatrix) (h.frozenLayer j z) τ (δ₀) :=
    ⟨ht,Frozen.Reference.lower h hj z h.frozen_above,(h.frozenStage j).symmetric (restore W z),
      h.selected hj z,Frozen.Reference.inverse h hj z h.frozen_above⟩
  refine (a.reading_error hd c.ne c.ritz).trans ?_
  exact (le_div_iff₀ ht).mpr (c.margin.le.trans (hr.trans (hh.trans hf)))

theorem Panel.signed (p : h.Panel hj z M C F) (x : UnitTorus) (l : Fin (m.probes (r₁)).m)
    (D : Op) :
    let v := h.selected hj z ((m.probes (r₁)).p l x)
    |h.frozenVectorRate j z 0 D x l - (-(⟪D v,v⟫_ℂ).re/τ)| ≤ ‖D‖*F := by
  intro v
  obtain ⟨ε,r,c,hf⟩ := p.test x l
  have he := Frozen.Reference.signed_direction h hj z h.frozen_above D _
    c.ne c.hr c.small c.margin c.ritz
  refine he.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hf (norm_nonneg D)))
  unfold entryBound
  exact le_of_eq (by ring)

private theorem paired_abs {a b u v G E : ℝ} (h : |a-u| ≤ G) (h' : |b-v| ≤ G)
    (he : |u-v| ≤ E) : |a-b| ≤ E+2*G := by
  rw [abs_le] at *
  constructor <;> linarith only [h,h',he]

theorem Panel.probe_pair (p : h.Panel hj z M C F) (p' : h.Panel hj z' M C F)
    (x : UnitTorus) (hK : 0 ≤ K) (hE : 0 ≤ E)
    (hp : ∀ l, ‖(m.probes (r₁)).p l x‖ ≤ K)
    (hu : ∀ l, let f := (m.probes (r₁)).p l x
      ‖h.selected hj z f - h.selected hj z' f‖ ≤ (τ)*E) :
    ‖h.frozenVector j z x - h.frozenVector j z' x‖ ≤ K*E + 2*(F/τ) := by
  have hf := p.nonneg
  have ht := s.grid.pos (j+1)
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro l
  rw [Pi.sub_apply,Real.norm_eq_abs]
  refine paired_abs (p.reading x l) (p'.reading x l) ?_
  rw [← sub_div,← Complex.sub_re,← inner_sub_right,abs_div,abs_of_pos ht,div_le_iff₀ ht]
  exact ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)).trans
    ((mul_le_mul (hp l) (hu l) (norm_nonneg _) hK).trans_eq (by ring))

theorem Panel.direction_pair (p : h.Panel hj z M C F) (p' : h.Panel hj z' M C F)
    (x : UnitTorus) (D : Op) (hU : 0 ≤ U)
    (hu : ∀ l, let f := (m.probes (r₁)).p l x
      let v := h.selected hj z f
      let u := h.selected hj z' f
      ‖⟪D v,v⟫_ℂ - ⟪D u,u⟫_ℂ‖/τ ≤ U) :
    ‖h.frozenVectorRate j z 0 D x - h.frozenVectorRate j z' 0 D x‖ ≤
      U + 2*(‖D‖*F) := by
  have hf := p.nonneg
  have ht := s.grid.pos (j+1)
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro l
  rw [Pi.sub_apply,Real.norm_eq_abs]
  refine paired_abs (p.signed x l D) (p'.signed x l D) ?_
  rw [← sub_div,neg_sub_neg,abs_div,abs_sub_comm,abs_of_pos ht,← Complex.sub_re]
  exact (div_le_div_of_nonneg_right (Complex.abs_re_le_norm _) ht.le).trans (hu l)

end Room
end Gauge
end Critical.Shield.Method.Vary
