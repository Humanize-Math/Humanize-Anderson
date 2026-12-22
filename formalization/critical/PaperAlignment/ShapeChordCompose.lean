import PaperAlignment.ShapeChordScale

/-! Composition of the mass, coupling and shape columns. The
kinetic column enters the two-resolvent sandwich separately. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 720000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
open Tangent Tangent.Match Tangent.Radii Tangent.Origin TwoLoop.Physical
open Room Outer RollingNoise.Six Outer.Residual.Touch
open Outer.Start Outer.Modulation
local notation "ν₁" => Seed.product P

variable {A y C R σ t : ℝ} {w : Input} {s : Gauge W φ m B A}
  {p : s.Shot y} {h : s.Room w} {ψ ρ : UnitTorusMollifier}
local notation "c₀" => h.contact p.bound p.arc
local notation "E₀" => h.safe (s.grid.firstFace y)
local notation "Op" => UnitTorusOperator

theorem ShapeFlight.test (r : p.ShapeFlight h ψ ρ C R σ t) (v : Input) (l : ℝ) :
    Start.Test (ν₁) (E₀) (c₀) (h.shapeJet ψ ρ v l)
      (|(c₀).S*v.2.1.1| * (R*R) + |v.2.1.2.1| * pairPrice R R +
        |l| * (pairPrice R R*(h.data.g/t^2))) := by
  have hc := zero_le_one.trans r.trial.regular.big
  have hs := (c₀).positive
  have hg := h.data.g_positive
  have hy : h.data.g/t^2 ≤ h.data.g := div_le_self hg.le (one_le_pow₀ r.unit)
  have ha : Start.Test (ν₁) (E₀) (c₀) (fun _ => (((c₀).S:ℂ)⁻¹ • (1:Op))) (R*R) :=
    r.trial.regular.scalar
  have hb : Start.Test (ν₁) (E₀) (c₀) (h.fresh φ) (pairPrice R R*h.data.g) :=
    r.trial.pair r.trial.source hc (r.cost.trans hy)
  have hd : Start.Test (ν₁) (E₀) (c₀)
      (shapeSource ψ ρ (Seed.copy W 0) h.data.i h.data.g) (pairPrice R R*(h.data.g/t^2)) :=
    r.trial.pair r.slope hc r.cost
  have ht := ((ha.shape_scale ((c₀).S*v.2.1.1)).add
    (hb.shape_scale (-(v.2.1.2.1/h.data.g)))).add (hd.shape_scale (-l))
  have hs' : ((c₀).S:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hg' : (h.data.g:ℂ) ≠ 0 := by exact_mod_cast hg.ne'
  have hg₀ : h.data.g = w.2.1.2.1 := (values h.pos w.2.1 h.inside).2.1
  rw [abs_neg,abs_neg,abs_div,abs_of_pos hg,
    show |v.2.1.2.1| / h.data.g * (pairPrice R R*h.data.g) =
      |v.2.1.2.1| * pairPrice R R by field_simp; ring] at ht
  refine ht.congr (.of_forall fun z => Or.inl ?_)
  dsimp only [Pi.add_apply]
  rw [shapeJet,map_sub,multiplication_one,map_smul,
    neg_smul,neg_smul,← sub_eq_add_neg,← sub_eq_add_neg,←hg₀]
  have hm : ((c₀).S*v.2.1.1) • (((c₀).S:ℂ)⁻¹ • (1:Op)) = (v.2.1.1:ℂ) • (1:Op) := by
    rw [scalar_swap,Complex.ofReal_mul,← mul_smul,mul_comm ((c₀).S:ℂ),mul_inv_cancel_right₀ hs']
  rw [hm,scalar_swap,scalar_swap (v.2.1.2.1/h.data.g),fresh,freeNoise,← mul_smul,
    Complex.ofReal_div,div_mul_cancel₀ _ hg']
  rfl

theorem ShapeFlight.paired (r : p.ShapeFlight h ψ ρ C R σ t) (v : Input) (l : ℝ) :
    Start.Paired (ν₁) (E₀) (c₀) (p.terminal h v (h.shapeJet ψ ρ v l))
      (4*(graphPrice R*‖kinetic v.2.1‖ + (|(c₀).S*v.2.1.1| * (R*R)
        + |v.2.1.2.1| * pairPrice R R + |l| * (pairPrice R R*(h.data.g/t^2))))) :=
  r.trial.paired v.2.1 (r.test v l)

end Critical.Shield.Method.Vary.Gauge.Shot
end