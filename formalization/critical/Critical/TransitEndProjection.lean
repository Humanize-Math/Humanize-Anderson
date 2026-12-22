import Critical.TransitEndForm
import Critical.TransitEndDecay
import Critical.MeterSandwich

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitEndProjectionInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
namespace Gauge.Room
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ} (h : s.Room w)
    (hj : j < s.grid.k) (z : ℕ → Ω) (v : Input) (D : UnitTorusOperator)
    (f : UnitTorusL2)

open Shot
local notation "τ" => s.grid.t (j+1)
local notation "γ" => 10*q.setup.δ

def faceContact (h : s.Room w) {j : ℕ} (hj : j < s.grid.k) :=
  h.contact hj.le (s.grid.arc_right j)

local notation "c₀" => h.faceContact hj

theorem face_time : (c₀).S = τ := by
  change RealAxis.HeatSymbol.time (-s.grid.logPoint (j+1)) = _
  rw [Mesh.logPoint_time,min_eq_left hj]

theorem face_solve : Local.op h.symbol (h.layer j z) τ (lift (c₀) z f) = f := by
  have he : Screen.corr (c₀).a τ = (c₀).a.L (c₀).s := by
    rw [← h.face_time hj,Contact.S,RealAxis.HeatSymbol.time,Screen.corr_radius (c₀).a
      (Real.exp_pos _),Real.log_exp,neg_neg]
  change Local.op (c₀).a ((c₀).b.A z) τ (lift (c₀) z f) = f
  rw [Local.op,he]
  exact ((c₀).inverse z).apply_inverse f

/-- Full resolvent test including the moving reference term. -/
def fullRate :=
  -Screen.form (movingForm τ w v D) (lift (c₀) z f)/τ

theorem fullRate_eq : h.fullRate hj z v D f =
    (c₀).base^2*(⟪sandwich (c₀) z v.2.1 D f,f⟫_ℂ).re/τ -
      Local.quad (drift τ w v) ((c₀).G z f)/τ := by
  have hb := (c₀).base_pos
  rw [fullRate,sandwich_pairing,Screen.form,movingForm,LinearMap.add_apply,
    LinearMap.comp_apply,Submodule.subtype_apply,ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.add_apply,lift_eq,inner_add_left,inner_add_left,inner_add_left,
    Complex.add_re,Complex.add_re,Complex.add_re,Local.quad]
  have ht := s.grid.pos (j+1)
  field_simp
  ring

/-- Auxiliary derivative with the physical correction following the kinetic
matrix. The decision itself uses the frozen correction. -/
def physicalSlope (h : s.Room w) (j : ℕ) (z : ℕ → Ω) (v : Input) (D : UnitTorusOperator)
    (S : Set UnitTorus) (p : UnitTorusL2) :=
  Local.derivative h.symbol (h.layer j z) (s.grid.t (j+1)) (10*q.setup.δ) S p
    (fun f => principalRate (s.grid.t (j+1)) w v f + Local.quad D (f:UnitTorusL2))

def physicalVectorRate (h : s.Room w) (j : ℕ) (z : ℕ → Ω) (v : Input) (D : UnitTorusOperator)
    (x : UnitTorus) :=
  let r := Real.sqrt (s.grid.t (j+1))
  fun i => h.physicalSlope j z v D (testing (m.C*(⌊A⌋₊:ℝ)*r) x) ((m.probes r).p i x)

theorem slope_compression {S : Set UnitTorus} {ε r : ℝ} (he : 0 ≤ ε)
    (hr : 0 < r) (hr' : r ≤ 1) (hl : ε*τ < r^2)
    (hc : Local.Ritz h.symbol (h.layer j z) τ ε S Set.univ f) :
    |h.physicalSlope j z v D S f - h.fullRate hj z v D f| ≤
      formPrice τ γ (q.setup.potential/s.startTime) v D *
        (2+4*(‖f‖^2 * τ/γ + 1))*r/τ := by
  have ht := s.grid.pos (j+1)
  have hd : 0 < γ := mul_pos (by norm_num) q.setup.pos
  have hs : ∀ u v : UnitTorusDomain,
      ⟪h.layer j z u,(v:UnitTorusL2)⟫_ℂ = ⟪(u:UnitTorusL2),h.layer j z v⟫_ℂ :=
    (h.stage j).symmetric (restore W z)
  have hg := h.gap hj z
  have hp := formPrice_nonneg ht hd (div_nonneg q.setup.bound s.startTime_pos.le) v D
  have hc' := hc.compare ht hd he hg
  rw [Local.reading,Local.reading,Local.global_trial ht hd hg hs (h.face_solve hj z f),
    div_le_iff₀ ht,add_mul,div_mul_cancel₀ _ ht.ne'] at hc'
  have hu := (h.relative hj z v D).compare ht hd hg hr hr' hp hs (h.face_solve hj z f)
    (lt_of_le_of_lt (sub_le_iff_le_add'.mpr hc') hl)
  rw [physicalSlope,← h.moving_eq ht v D,fullRate,neg_div,sub_neg_eq_add]
  exact hu.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add (Local.cost f ht hd hg _) le_rfl) (by norm_num))) hp) hr.le) ht.le)

end Gauge.Room
end Critical.Shield.Method.Vary
