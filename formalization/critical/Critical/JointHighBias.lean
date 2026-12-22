import Critical.JointHighFromCut

/-! The delayed field is uncentered. Only the earlier first-order
estimate is needed to remove its mean. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source

namespace PointCut.Look
open Point.High Set

variable {b : Look Ω m} {K V : ℝ} {v : ℕ → Look Ω m}


open Alarm.Mass.Force
open Trajectory.FirstContact.Contact.HeatBudget

def pin (b : Look Ω m) (f : EuclideanRealL2) :=
  (frame (Real.exp_pos b.x) b.u).adjoint f

def smooth (b : Look Ω m) (j : ℕ) (f : EuclideanRealL2) :=
  terminalSmoothing (1/8) (b.pastTime j) (by norm_num) (b.a.r.pos _) (b.pin f)

theorem input_eq (b : Look Ω m) (j : ℕ) (z : Space Ω) (f : EuclideanRealL2) :
    b.input j z f = b.smooth j f := by
  rw [input,b.view_eq]
  rfl

theorem pin_norm (b : Look Ω m) (z : Space Ω) (f : EuclideanRealL2) : ‖b.pin f‖ ≤ ‖f‖ := by
  rw [pin,← b.view_eq z]
  exact (b.window z).lift_norm _

def date (b : Look Ω m) (j : ℕ) := b.a.r.logPoint (b.prev j+1)

theorem date_time (b : Look Ω m) (j : ℕ) (hj : b.prev j < b.a.r.k) :
    radiusTime (b.date j) = b.pastTime j := by
  rw [date,Mesh.logPoint,min_eq_left hj,radiusTime,Real.exp_log (Real.sqrt_pos.mpr (b.a.r.pos _)),
    Real.sq_sqrt (b.a.r.pos _).le]
  rfl

theorem delayed_field (b : Look Ω m) (j : ℕ) (hj : b.prev j < b.a.r.k) :
    b.atDelay j = courseField b.a (b.prev j) (b.date j) := by
  funext z
  rw [courseField,arcPotential,date_time _ _ hj]
  rfl

theorem smooth_eq (b : Look Ω m) (j : ℕ) (hj : b.prev j < b.a.r.k)
    (f : EuclideanRealL2) :
    b.smooth j f = torusFourierHeat _ (peeling (b.date j)).le
      (torusFourierHeat _ (peeling (b.date j)).le (b.pin f)) := by
  rw [smooth,terminalSmoothing_eq_torusFourierHeat,
    torusFourierHeat_unit_add_apply (peeling (b.date j)).le (peeling (b.date j)).le]
  congr 2
  rw [date_time _ _ hj]
  ring

def bias (P : ProbabilityMeasure Ω) (b : Look Ω m) (j : ℕ) (f g : EuclideanRealL2) :=
  ∫ z, b.delayed j z f g ∂(supply P)

theorem Valid.bias_bound (hb : b.Valid W φ L B J rates e K)
    (hm : MovingProbes m) (j : ℕ) (hj : b.prev j < b.j) (f g : EuclideanRealL2) :
    b.pastTime j/radiusTime b.x*|b.bias P j f g| ≤
      ‖f‖*‖g‖*(coupling b.a.i.strength b.a.i.ε)^(63/32:ℝ) := by
  have he := hj.trans_le hb.level
  let t := b.date j
  let V := courseField b.a (b.prev j) t
  have hx : t ∈ b.a.r.arc (b.prev j) := b.a.r.arc_right _
  obtain ⟨hv,hs⟩ := hb.record.control_stationary hm he.le hx
  obtain ⟨U,hU,hb'⟩ := hv.avg_bound (supply P) hs
  have ho := (hb.past.orders _ hj _ hx).first
  let T := torusFourierHeat (L := 1) _ (peeling t).le
  let F := T (b.pin f)
  let G := T (b.pin g)
  obtain ⟨M,hM⟩ := hv.measured (T F) (T G)
  have hi : Integrable (fun z => ⟪T F,V z (T G)⟫_ℂ) (supply P) :=
    (integrable_const M).mono' hM.meas.aestronglyMeasurable (.of_forall hM.size)
  have hf : b.bias P j f g = radiusTime b.x * (⟪F,(T*U*T) G⟫_ℂ).re := by
    simp only [bias,delayed,input_eq,delayed_field _ _ he,smooth_eq _ _ he,integral_const_mul]
    have hi' : (∫ z, (⟪T F,V z (T G)⟫_ℂ).re ∂(supply P)) =
        (∫ z, ⟪T F,V z (T G)⟫_ℂ ∂(supply P)).re := integral_re hi
    have hu : ⟪T F,U (T G)⟫_ℂ = ∫ z, ⟪T F,V z (T G)⟫_ℂ ∂(supply P) := hU _ _
    change radiusTime b.x * (∫ z, (⟪T F,V z (T G)⟫_ℂ).re ∂(supply P)) = _
    rw [hi',← hu]
    unfold T
    rw [torusFourierHeat_inner_symmetric]
    rfl
  have hk : radiusTime t * ‖T*U*T‖ ≤
      (coupling b.a.i.strength b.a.i.ε)^(63/32:ℝ) :=
    (mul_le_mul_of_nonneg_left hb' (Mass.pos t).le).trans ho
  obtain ⟨z,_⟩ := (show ∀ᵐ _ ∂(supply P), True from .of_forall fun _ => trivial).exists
  have hx (x : EuclideanRealL2) : ‖T (b.pin x)‖ ≤ ‖x‖ :=
    ((T.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _)
      (torusFourierHeat_norm_le _ _))).trans (b.pin_norm z x)
  have h₀ : ‖F‖ ≤ ‖f‖ := hx f
  have h₁ : ‖G‖ ≤ ‖g‖ := hx g
  rw [hf,abs_mul,abs_of_pos (Mass.pos _),← mul_assoc,div_mul_cancel₀ _ (Mass.pos _).ne',
    ← date_time _ _ he]
  refine (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans
    ((norm_inner_le_norm _ _).trans (mul_le_mul h₀
      (((T*U*T).le_opNorm _).trans (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _)))
      (norm_nonneg _) (norm_nonneg _)))) (Mass.pos t).le).trans ?_
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hk (by positivity))

end PointCut.Look
end Critical.Shield.Method
