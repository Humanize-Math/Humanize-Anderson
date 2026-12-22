import PaperAlignment.CommonComplete
import Critical.TransitArcMassOffset

/-! The signed mass term, retained before taking the absolute value,
controls the displacement even if the two histories differ. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact
variable {b : Course (Space Ω) m} {n' t D η : ℝ} {y z : Contact (Space Ω) β}
  {u v : Space Ω → UnitTorusL2}


theorem StripChoice.offset (h : StripChoice W φ m B M x a) {x' : Trajectory.Body}
    (h' : StripChoice W φ m B M x' b) (v : Gauge W φ m B M)
    (hx : Trajectory.Body.Safe β J M x) (hx' : Trajectory.Body.Safe β J M x')
    (he : x.2 = x'.2) : MassOffset a b (x'.1-x.1) := by
  have hh := h.pair h' v hx hx' he
  refine ⟨hh.symbol,hh.left,?_⟩
  have hd := mass_offset v hx hx.mass hx'.mass
  intro u w
  rw [Energy,Energy,(h.origin v).2.1,(h'.origin v).2.1]
  have hw := hd.start u w
  rw [he] at hw
  change Energy (v.sample x') u 0 w - Energy (v.sample (x.1,x'.2)) u 0 w =
    (x'.1-x.1)*‖u w‖^2 at hw
  rw [← he] at hw
  exact hw

theorem StripChoice.variance (h : StripChoice W φ m B M x a)
    (hx : Trajectory.Body.Safe β J M x) (v : Gauge W φ m B M) :
    a.i.variance = x.2.1^2 := by
  rcases h with ⟨s,rfl⟩|⟨N,s,he,rfl⟩
  · exact congrArg (·^2) (values s.pos x hx.toInside).2.1
  have hl := (Nat.lt_floor_add_one N).le.trans_eq he.symm
  rw [(clocks s v x hl he.le).1]
  exact congrArg (·^2) (values v.pos x hx.toInside).2.1

local notation "E₀" => torusOperatorMode 1 (0:Grid 4)

theorem response_lower (hy : Solution a i t y) (w : Space Ω) :
    1 + 2*y.base*Alarm.Kernel.constant y.field w ≤ ‖y.response w‖^2 := by
  have he : (⟪E₀,y.response w⟫_ℂ).re =
      1 + y.base*Alarm.Kernel.constant y.field w := by
    rw [Contact.response,inner_smul_right,Complex.re_ofReal_mul,
      inv_mul_eq_div,div_eq_iff y.base_pos.ne']
    linarith only [y.scalar_moving hy.unit w]
  have hh := (Complex.re_le_norm _).trans (norm_inner_le_norm E₀ (y.response w))
  rw [(torusOperatorMode_orthonormal 1).norm_eq_one,one_mul,he] at hh
  linarith only [hh,sq_nonneg (‖y.response w‖-1)]

theorem signed_shift (P : ProbabilityMeasure Ω) (q : Plan β) :
    ∀ᶠ M in atTop, ∀ {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {m : Method q.setup} {a b : Course (Space Ω) m} {n n' i j D t}
      {y z : Contact (Space Ω) β},
      Schedule W a n M → Schedule W b n' M → MassOffset a b (-D) → 0 ≤ D →
      Face b t j → Paid W b n' j → Solution a i t y → Solution b j t z →
      Chargeable (supply P) y.response a.τ (2/β) β M →
      D * (1 + 2*y.base*(∫ w, Alarm.Kernel.constant y.field w ∂supply P)) ≤
        (∫ w, Alarm.Kernel.constant z.field w ∂supply P) -
        (∫ w, Alarm.Kernel.constant y.field w ∂supply P) + Real.exp (-(β*M)/60) := by
  filter_upwards [aggregate P q (2/β)] with M h
  intro W m a b n n' i j D t y z sa sb he hd hj hb hy hz hu
  obtain ⟨F,hF,hg,hp⟩ := h sb hj.bound hb he.time hu
  have ha := hy.symbol.trans (he.symbol.trans hz.symbol.symm)
  have ht := neg_injective (hy.time.trans hz.time.symm)
  have hf (w) :
      D * (1 + 2*y.base*Alarm.Kernel.constant y.field w) ≤
        (Alarm.Kernel.constant z.field w - Alarm.Kernel.constant y.field w) + F w := by
    have hh : Alarm.Kernel.constant y.field w - Alarm.Kernel.constant z.field w ≤
        Energy b y.response j w - Energy a y.response i w := by
      have hh := y.upper_price z ha ht hy.unit w
      rw [hy.phase,hz.phase] at hh
      exact hh
    linarith only [hh,mul_le_mul_of_nonneg_left (response_lower hy w) hd,
      sa.increasing y.response i w,he.start y.response w,hg w]
  have hi := hy.integrable P
  have hk := hz.integrable P
  have hl : Integrable (fun w => 1 + 2*y.base*Alarm.Kernel.constant y.field w) (supply P) :=
    (integrable_const _).add (hi.const_mul _)
  have hu' := integral_mono (hl.const_mul D) ((hk.sub' hi).add hF) hf
  simp only [Pi.add_apply] at hu'
  rw [integral_const_mul,integral_add (integrable_const _) (hi.const_mul _),
    integral_const,measureReal_univ_eq_one,one_smul,integral_const_mul,
    integral_add (hk.sub' hi) hF,integral_sub hk hi] at hu'
  exact hu'.trans (add_le_add le_rfl hp)

end Critical.Shield.Reset
