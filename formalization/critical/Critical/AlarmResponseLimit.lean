import Critical.AlarmRays

/-! Simultaneous weak limits of the scaled resolvent in the moving
chart and its marked quadratic form. The marked operator retains the
full complex norm before projection to the Euclidean real space. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Readout Filter
open scoped ENNReal FixedMass ComplexConjugate InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
set_option maxHeartbeats 850000

variable {b : Window} {δ : ℝ}

theorem Stage.inverse_bound {a : RealAxis.HeatSymbol} {A : Hamiltonian}
    {s : ℝ} (p : Stage a A s δ) (hd : 0 < δ) : ‖p.R‖ ≤ s/δ := by
  have hc : Coercive (Local.op a A s) (s/δ) 0 := by
    intro u
    rw [zero_mul,add_zero]
    have hh := p.lower u
    rw [level_eq,Screen.mass] at hh
    rw [div_mul_eq_mul_div,div_le_iff₀ p.pos] at hh
    rw [div_mul_eq_mul_div,le_div_iff₀ hd]
    linarith only [hh]
  simpa only [abs_of_pos (div_pos p.pos hd),abs_zero,add_zero] using hc.estimate p.eqn

namespace Earlier
variable (d : Earlier b δ)

def current (p : Stage b.a b.A b.t δ) : Earlier b δ :=
  ⟨b.t,b.A,p,fun _ => le_rfl⟩

def output : EuclideanRealL2 →L[ℝ] UnitTorusL2 :=
  (d.stage.R.restrictScalars ℝ) ∘L (b.t⁻¹ • b.view.adjoint)

theorem output_apply (f : EuclideanRealL2) :
    d.output f = d.stage.response b.t (b.view.adjoint f) := rfl

theorem output_bound (hd : 0 < δ) (h : d.s ≤ b.t) : ‖d.output‖ ≤ δ⁻¹ := by
  refine d.output.opNorm_le_bound (inv_pos.mpr hd).le fun f => ?_
  rw [output_apply,Stage.response]
  refine (d.stage.R.le_opNorm _).trans ?_
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (inv_pos.mpr b.pos).le]
  refine (mul_le_mul ((d.stage.inverse_bound hd).trans
    (div_le_div_of_nonneg_right h hd.le))
    (mul_le_mul_of_nonneg_left (b.lift_norm f) (inv_pos.mpr b.pos).le)
    (mul_nonneg (inv_pos.mpr b.pos).le (norm_nonneg _))
    (div_pos b.pos hd).le).trans_eq ?_
  have := b.pos
  field_simp
  ring

def zoom : RealOp := b.view ∘L d.output
def marked : RealOp := d.output.adjoint ∘L d.output

theorem zoom_bound (hd : 0 < δ) (h : d.s ≤ b.t) : ‖d.zoom‖ ≤ δ⁻¹ :=
  (b.view.opNorm_comp_le d.output).trans ((mul_le_mul
    (@chart_norm b.z b.L ⟨b.lpos⟩) (d.output_bound hd h) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul _))

theorem marked_bound (hd : 0 < δ) (h : d.s ≤ b.t) : ‖d.marked‖ ≤ δ⁻¹^2 := by
  refine (d.output.adjoint.opNorm_comp_le d.output).trans ?_
  rw [ContinuousLinearMap.adjoint.norm_map,← sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (d.output_bound hd h) _

theorem marked_pair (f : EuclideanRealL2) :
    ⟪f,d.marked f⟫_ℝ = ‖d.stage.response b.t (b.view.adjoint f)‖^2 := by
  rw [marked,ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right,
    real_inner_self_eq_norm_sq,output_apply]

theorem zoom_pair (f g : EuclideanRealL2) :
    ⟪f,d.zoom g⟫_ℝ =
      (⟪b.view.adjoint f,d.stage.response b.t (b.view.adjoint g)⟫_ℂ).re := by
  rw [Window.lift_pair]
  rfl

theorem zoom_real (f : UnitTorusL2) (hr : unitTorusL2Conjugation f = f) :
    ⟪b.view f,d.zoom (b.view f)⟫_ℝ = (⟪f,d.stage.R f⟫_ℂ).re/b.t := by
  have he : b.view.adjoint (b.view f) = f := @chart_exact b.z b.L ⟨b.lpos⟩ _ hr
  rw [zoom_pair,he,Stage.response,map_smul,inner_smul_right,Complex.re_ofReal_mul,
    div_eq_mul_inv,mul_comm]

end Earlier

structure ResponseLimits {w : ℕ → Window} {δ : ℝ}
    (d : ∀ n, Earlier (w n) δ) (R S : RealOp) : Prop where
  prior : ∀ n, (d n).s ≤ (w n).t
  size : ‖R‖ ≤ δ⁻¹
  second : ‖S‖ ≤ δ⁻¹^2
  weak : ∀ f g, Tendsto (fun n => ⟪f,(d n).zoom g⟫_ℝ) atTop (𝓝 ⟪f,R g⟫_ℝ)
  mark : ∀ f g, Tendsto (fun n => ⟪f,(d n).marked g⟫_ℝ) atTop (𝓝 ⟪f,S g⟫_ℝ)

variable {w : ℕ → Window} {d : ∀ n, Earlier (w n) δ} {R S : RealOp}

theorem select_response (hd : 0 < δ) (h : ∀ n, (d n).s ≤ (w n).t) :
    ∃ (ρ : ℕ → ℕ) (R S : RealOp), StrictMono ρ ∧
      ResponseLimits (w := w ∘ ρ) (fun n => d (ρ n)) R S := by
  letI : TopologicalSpace.SeparableSpace EuclideanRealL2 :=
    inferInstanceAs (TopologicalSpace.SeparableSpace (Lp ℝ 2 (volume : Measure (Coordinates 4))))
  let B := fun i : Bool => if i then δ⁻¹^2 else δ⁻¹
  let A := fun i : Bool => if i then fun n => (d n).marked else fun n => (d n).zoom
  have hb (i : Bool) : 0 ≤ B i := by cases i <;> simp only [B] <;> positivity
  have ha (i : Bool) (n) : ‖A i n‖ ≤ B i := by
    cases i
    · exact (d n).zoom_bound hd (h n)
    · exact (d n).marked_bound hd (h n)
  obtain ⟨ρ,T,hρ,hh⟩ := exists_weak_operator_family_subsequence_real B hb A ha
  exact ⟨ρ,T false,T true,hρ,fun n => h (ρ n),(hh false).1,(hh true).1,
    (hh false).2,(hh true).2⟩

theorem select_responses (hd : 0 < δ) (a : ℕ → ∀ n, Earlier (w n) δ)
    (h : ∀ j n, (a j n).s ≤ (w n).t) :
    ∃ (ρ : ℕ → ℕ) (R S : ℕ → RealOp), StrictMono ρ ∧
      ∀ j, ResponseLimits (w := w ∘ ρ) (fun n => a j (ρ n)) (R j) (S j) := by
  letI : TopologicalSpace.SeparableSpace EuclideanRealL2 :=
    inferInstanceAs (TopologicalSpace.SeparableSpace (Lp ℝ 2 (volume : Measure (Coordinates 4))))
  let B := fun i : ℕ × Bool => if i.2 then δ⁻¹^2 else δ⁻¹
  let A := fun i : ℕ × Bool => if i.2 then fun n => (a i.1 n).marked else fun n => (a i.1 n).zoom
  have hb (i : ℕ × Bool) : 0 ≤ B i := by
    rcases i with ⟨j,_|_⟩ <;> simp only [B] <;> positivity
  have ha (i : ℕ × Bool) (n) : ‖A i n‖ ≤ B i := by
    rcases i with ⟨j,_|_⟩
    · exact (a j n).zoom_bound hd (h j n)
    · exact (a j n).marked_bound hd (h j n)
  obtain ⟨ρ,T,hρ,hh⟩ := exists_weak_operator_family_subsequence_real B hb A ha
  exact ⟨ρ,fun j => T (j,false),fun j => T (j,true),hρ,fun j =>
    ⟨fun n => h j (ρ n),(hh (j,false)).1,(hh (j,true)).1,
      (hh (j,false)).2,(hh (j,true)).2⟩⟩

namespace ResponseLimits
variable (x : ResponseLimits d R S)
include x

theorem sub {ρ : ℕ → ℕ} (hρ : StrictMono ρ) :
    ResponseLimits (w := w ∘ ρ) (fun n => d (ρ n)) R S :=
  ⟨fun n => x.prior (ρ n),x.size,x.second,fun f g => (x.weak f g).comp hρ.tendsto_atTop,
    fun f g => (x.mark f g).comp hρ.tendsto_atTop⟩

theorem pair (f : EuclideanRealL2) :
    Tendsto (fun n => (⟪(w n).view.adjoint f,
      (d n).stage.response (w n).t ((w n).view.adjoint f)⟫_ℂ).re)
      atTop (𝓝 ⟪f,R f⟫_ℝ) :=
  (x.weak f f).congr' (.of_forall fun n => (d n).zoom_pair f f)

theorem marked (f : EuclideanRealL2) :
    Tendsto (fun n => ‖(d n).stage.response (w n).t ((w n).view.adjoint f)‖^2)
      atTop (𝓝 ⟪f,S f⟫_ℝ) :=
  (x.mark f f).congr' (.of_forall fun n => (d n).marked_pair f)

theorem moving (hd : 0 < δ) {g : ℕ → UnitTorusL2} {f : EuclideanRealL2}
    (hr : ∀ n, unitTorusL2Conjugation (g n) = g n)
    (hg : Tendsto (fun n => (w n).view (g n)) atTop (𝓝 f)) :
    Tendsto (fun n => (⟪g n,(d n).stage.R (g n)⟫_ℂ).re/(w n).t)
      atTop (𝓝 ⟪f,R f⟫_ℝ) :=
  (tendsto_rareWeakOperator_moving_inner (fun n => (d n).zoom) R
    (.of_forall fun n => (d n).zoom_bound hd (x.prior n)) x.weak _ _ f f hg hg).congr'
      (.of_forall fun n => (d n).zoom_real _ (hr n))

end ResponseLimits
end Critical.Shield.Alarm

