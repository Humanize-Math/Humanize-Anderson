import Critical.JointHighDomain
import Critical.AlarmCorrectionTests

/-! The response to a lifted Euclidean source in the observation
window. The estimates use the scaled inverse bound, independently
of the native norm of the potential. -/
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
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source


namespace PointCut.Look
open Point.High Set

variable {b : Look Ω m} {K : ℝ} {v : ℕ → Look Ω m} {ω : ℕ → Space Ω}

def window (b : Look Ω m) (ω : Space Ω) : Window :=
  let w := Real.exp b.x
  ⟨b.a.a,(b.a.pre b.j).A ω,radiusTime b.x,Mass.pos _,b.u,m.probes w,m.C*⌊b.N⌋₊*w,m.width.B*w⟩

theorem length_eq (b : Look Ω m) (ω : Space Ω) :
    (b.window ω).L = (Real.exp b.x)⁻¹ := by
  change (Real.sqrt ((Real.exp b.x)^2))⁻¹ = _
  rw [Real.sqrt_sq (Real.exp_pos _).le]

theorem period (h : ∀ n, (v n).Valid W φ L B J rates e K)
    (hN : Tendsto (fun n => (v n).N) atTop atTop) (ω : ℕ → Space Ω) :
    Tendsto (fun n => ((v n).window (ω n)).L) atTop atTop := by
  simp only [length_eq]
  exact tendsto_inv_nhdsGT_zero.comp
    (tendsto_nhdsWithin_iff.mpr ⟨radii h hN ω,.of_forall fun _ => Real.exp_pos _⟩)

theorem view_eq (b : Look Ω m) (ω : Space Ω) :
    (b.window ω).view = frame (Real.exp_pos b.x) b.u := by
  let F (t : ℝ) (ht : 0 < t) := @chart b.u t ⟨ht⟩
  have hh (t s : ℝ) (ht : 0 < t) (hs : 0 < s) (h : t = s) : F t ht = F s hs := by
    subst t; rfl
  exact hh _ _ (b.window ω).lpos (inv_pos.mpr (Real.exp_pos _)) (b.length_eq ω)

variable (h : b.Valid W φ L B J rates e K) (z : Space Ω)

def Valid.response (f : EuclideanRealL2) : UnitTorusDomain :=
  ⟨b.inverse z ((((radiusTime b.x)⁻¹:ℝ):ℂ) • (b.window z).view.adjoint f),
    (h.solve z).inDomain _⟩

theorem Valid.response_eq (f : EuclideanRealL2) :
    (h.response z f : UnitTorusL2) =
      scaled (Real.exp b.x) (b.inverse z) ((b.window z).view.adjoint f) := by
  unfold response
  simp only [map_smul]
  rfl

theorem Valid.bound (f : EuclideanRealL2) :
    ‖(h.response z f:UnitTorusL2)‖ ≤ β⁻¹*‖f‖ := by
  rw [h.response_eq]
  exact ((scaled _ _).le_opNorm _).trans (mul_le_mul (h.inverse_bound z).1
    ((b.window z).lift_norm f) (norm_nonneg _) (inv_pos.mpr q.setup.beta).le)

theorem Valid.source (f : EuclideanRealL2) :
    ‖(b.a.pre b.j).A z (h.response z f)‖ ≤
      (b.window z).L^2*((1+β⁻¹)*‖f‖) := by
  let u := h.response z f
  let w := b.window z
  have ht := Mass.pos b.x
  have hh : Local.op b.a.a ((b.a.pre b.j).A z) (radiusTime b.x) u =
      ((((radiusTime b.x)⁻¹:ℝ):ℂ) • w.view.adjoint f) := (h.solve z).apply_inverse _
  rw [Local.op_apply] at hh
  have hc : ‖Screen.corr b.a.a (radiusTime b.x) (u:UnitTorusL2)‖ ≤
      (radiusTime b.x)⁻¹*(β⁻¹*‖f‖) :=
    ((Screen.corr b.a.a _).le_opNorm _).trans (mul_le_mul (TestingScale.corr_size _ ht)
      (h.bound z f) (norm_nonneg _) (inv_pos.mpr ht).le)
  rw [eq_sub_of_add_eq hh]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (inv_pos.mpr ht).le]
  refine (add_le_add (mul_le_mul_of_nonneg_left (w.lift_norm f)
    (inv_pos.mpr ht).le) hc).trans_eq ?_
  rw [show (b.window z).L^2 = (radiusTime b.x)⁻¹ by rw [length_eq,inv_pow]; rfl]
  ring

variable {R : Point.High.Inverse}

private theorem pair (x : ℝ) (u : UnitTorus) (T : UnitTorusOperator) (f : EuclideanRealL2) :
    realize (Real.exp_pos x) u T f =
      frame (Real.exp_pos x) u (T ((frame (Real.exp_pos x) u).adjoint f)) := rfl

theorem Limits.response (hl : Limits v ω R) (hv : ∀ n, (v n).Valid W φ L B J rates e K)
    (f g : EuclideanRealL2) :
    Tendsto (fun n => ⟪g,((v n).window (ω n)).view ((hv n).response (ω n) f)⟫_ℝ)
      atTop (𝓝 ⟪g,R f⟫_ℝ) := by
  simp only [Valid.response_eq,view_eq]
  have hh := hl g f
  simp only [pair] at hh
  exact hh

theorem Limits.symmetric (hl : Limits v ω R) (hv : ∀ n, (v n).Valid W φ L B J rates e K)
    (f g : EuclideanRealL2) : ⟪f,R g⟫_ℝ = ⟪R f,g⟫_ℝ := by
  rw [real_inner_comm g (R f)]
  refine tendsto_nhds_unique (hl.response hv g f) ((hl.response hv f g).congr fun n => ?_)
  rw [Valid.response_eq,Valid.response_eq,← ContinuousLinearMap.adjoint_inner_left,
    ← ContinuousLinearMap.adjoint_inner_left,real_inner_comm _ (((v n).window (ω n)).view.adjoint g)]
  simp only [scaled,ContinuousLinearMap.smul_apply,real_inner_smul_left,real_inner_smul_right,
    real_pair,(hv n).real (ω n)]

end PointCut.Look
end Critical.Shield.Method
